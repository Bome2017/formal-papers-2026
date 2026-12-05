module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2609_05572.BasicLemmas

import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid

/-!
# Homeomorphism Between the Open Cube and the Open Probability Simplex

This module formalizes the Sutskever–Hinton probability-sharing construction and proves that the
iterated sharing map $\Phi : (0, 1)^M \to \Delta^\circ$ ($M = 2^n - 1$) is a homeomorphism with
explicit rational inverse $\Phi^{-1}$, following Sections 2 and 3 of Gleb Smirnov's paper
*Deep belief networks are exact* (`arXiv:2609.05572v1`).

## Main declarations

- `Papers.arxiv_2609_05572.toProbDist_bind_shareKernel`: one-step pushforward identity relating
  the Markov kernel `shareKernel` to the linear operator `shareStep`.
- `Papers.arxiv_2609_05572.iteratedSharing_xZero`,
  `Papers.arxiv_2609_05572.iteratedSharing_xTarget`: closed-form product formulas for
  $\Phi(p)(x_0)$ and $\Phi(p)(x_{i+1})$.
- `Papers.arxiv_2609_05572.iteratedSharing_tail_sum`: identity showing that the remaining tail
  mass $\Phi(p)(x_0) + \sum_{m \ge i} \Phi(p)(x_{m+1})$ equals $\prod_{j < i} (1 - p_j)$.
- `Papers.arxiv_2609_05572.iteratedSharing_mem_openSimplex`,
  `Papers.arxiv_2609_05572.invSharing_mem_openCube`: range and domain invariants on $(0, 1)^M$
  and $\Delta^\circ$.
- `Papers.arxiv_2609_05572.invSharing_iteratedSharing`,
  `Papers.arxiv_2609_05572.iteratedSharing_invSharing`: mutual inverse identities on $(0, 1)^M$
  and $\Delta^\circ$.
- `Papers.arxiv_2609_05572.continuous_iteratedSharing`,
  `Papers.arxiv_2609_05572.continuousOn_invSharing`,
  `Papers.arxiv_2609_05572.sharingHomeomorph`: continuity and the homeomorphism
  $\Phi : (0, 1)^{2^n - 1} \simeq_t \Delta^\circ$.

## Source correspondence

Source file: `main.tex` (`arXiv:2609.05572v1`):
- Section 2 (, lines 201–248, 459–468): `toProbDist_bind_shareKernel`,
  `iteratedSharing_xZero`, `iteratedSharing_xTarget`, `iteratedSharing_tail_sum`.
- Section 3 (, lines 514–537): `iteratedSharing_mem_openSimplex`,
  `invSharing_mem_openCube`, `invSharing_iteratedSharing`, `iteratedSharing_invSharing`,
  `continuous_iteratedSharing`, `continuousOn_invSharing`, `sharingHomeomorph`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_05572

/-! ### One-step Markov kernel bridge -/

section KernelBridge

private lemma shareKernel_eq {n : ℕ} (x₀ xᵢ : Fin n → Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    shareKernel x₀ xᵢ p hp0 hp1 x =
      if x = x₀ then
        (bernoulliBool p hp0 hp1).map (fun b ↦ if b then xᵢ else x₀)
      else
        PMF.pure x :=
  rfl

private lemma shareKernel_apply_xZero {n : ℕ} {x₀ xᵢ : Fin n → Bool} (hne : x₀ ≠ xᵢ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → Bool) :
    shareKernel x₀ xᵢ p hp0 hp1 x₀ y =
      if y = x₀ then ENNReal.ofReal (1 - p)
      else if y = xᵢ then ENNReal.ofReal p
      else 0 := by
  rw [shareKernel_eq]
  simp only [↓reduceIte, PMF.map_apply]
  rw [tsum_fintype, Fintype.sum_bool]
  by_cases hy0 : y = x₀
  · subst hy0
    simp [hne]
  · by_cases hyi : y = xᵢ
    · subst hyi
      simp [hy0]
    · simp [hy0, hyi]

private lemma shareKernel_apply_of_ne {n : ℕ} {x₀ xᵢ x : Fin n → Bool} (hx : x ≠ x₀)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → Bool) :
    shareKernel x₀ xᵢ p hp0 hp1 x y = if y = x then 1 else 0 := by
  rw [shareKernel_eq]
  simp [hx, PMF.pure_apply]

/-- Pushing a finite probability mass function `μ` through `shareKernel x₀ xᵢ p hp0 hp1` acts on
real probability vectors by the linear sharing operator `shareStep x₀ xᵢ p`. -/
theorem toProbDist_bind_shareKernel {n : ℕ} (μ : PMF (Fin n → Bool))
    {x₀ xᵢ : Fin n → Bool} (hne : x₀ ≠ xᵢ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (μ.bind (shareKernel x₀ xᵢ p hp0 hp1)).toProbDist =
      shareStep x₀ xᵢ p μ.toProbDist := by
  ext y
  rw [PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  by_cases hy0 : y = x₀
  · subst hy0
    have hrest : ∑ x ∈ Finset.univ.erase y,
        μ x * shareKernel y xᵢ p hp0 hp1 x y = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxne : x ≠ y := (Finset.mem_erase.mp hx).1
      rw [shareKernel_apply_of_ne hxne,
        ite_eq_right_iff.mpr (fun h ↦ (hxne h.symm).elim), mul_zero]
    rw [hrest, add_zero, shareKernel_apply_xZero hne,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
      mul_comm, shareStep_apply_left, PMF.toProbDist_apply]
  · by_cases hyi : y = xᵢ
    · subst hyi
      have hmem : y ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩
      have hrest : ∑ x ∈ Finset.univ.erase x₀,
          μ x * shareKernel x₀ y p hp0 hp1 x y = μ y := by
        rw [← Finset.add_sum_erase (Finset.univ.erase x₀) _ hmem]
        have hzero : ∑ x ∈ (Finset.univ.erase x₀).erase y,
            μ x * shareKernel x₀ y p hp0 hp1 x y = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [shareKernel_apply_of_ne hx0,
            ite_eq_right_iff.mpr (fun h ↦ (hxy h.symm).elim), mul_zero]
        rw [hzero, add_zero, shareKernel_apply_of_ne hy0,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
      rw [hrest, shareKernel_apply_xZero hne, ite_eq_right_iff.mpr (fun h ↦ (hy0 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top μ x₀) ENNReal.ofReal_ne_top)
          (PMF.apply_ne_top μ y),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, add_comm, mul_comm,
        shareStep_apply_right hne, PMF.toProbDist_apply, PMF.toProbDist_apply]
    · have hmem : y ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩
      have hrest : ∑ x ∈ Finset.univ.erase x₀,
          μ x * shareKernel x₀ xᵢ p hp0 hp1 x y = μ y := by
        rw [← Finset.add_sum_erase (Finset.univ.erase x₀) _ hmem]
        have hzero : ∑ x ∈ (Finset.univ.erase x₀).erase y,
            μ x * shareKernel x₀ xᵢ p hp0 hp1 x y = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [shareKernel_apply_of_ne hx0,
            ite_eq_right_iff.mpr (fun h ↦ (hxy h.symm).elim), mul_zero]
        rw [hzero, add_zero, shareKernel_apply_of_ne hy0,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
      rw [hrest, shareKernel_apply_xZero hne, ite_eq_right_iff.mpr (fun h ↦ (hy0 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hyi h).elim),
        mul_zero, zero_add, shareStep_apply_of_ne hy0 hyi, PMF.toProbDist_apply]

end KernelBridge

/-! ### Closed-form evaluation and tail-mass formulas for `iteratedSharing` -/

section IteratedFormulas

private lemma foldl_shareStep_xZero {n : ℕ} (p : Fin (2 ^ n - 1) → ℝ) :
    ∀ (k : ℕ) (φ : Fin k → Fin (2 ^ n - 1)) (μ : (Fin n → Bool) → ℝ),
      Fin.foldl k (fun acc i ↦ shareStep (xZero n) (xTarget n (φ i)) (p (φ i)) acc) μ
        (xZero n) =
      (∏ i : Fin k, (1 - p (φ i))) * μ (xZero n)
  | 0, _, μ => by simp [Fin.foldl_zero]
  | k + 1, φ, μ => by
    rw [Fin.foldl_succ, foldl_shareStep_xZero p k (fun i ↦ φ i.succ),
      shareStep_apply_left, Fin.prod_univ_succ]
    ring

private lemma foldl_shareStep_xTarget_of_forall_ne {n : ℕ} (p : Fin (2 ^ n - 1) → ℝ) :
    ∀ (k : ℕ) (φ : Fin k → Fin (2 ^ n - 1)) (μ : (Fin n → Bool) → ℝ)
      (m : Fin (2 ^ n - 1)), (∀ i : Fin k, φ i ≠ m) →
      Fin.foldl k (fun acc i ↦ shareStep (xZero n) (xTarget n (φ i)) (p (φ i)) acc) μ
        (xTarget n m) =
      μ (xTarget n m)
  | 0, _, μ, _, _ => by simp [Fin.foldl_zero]
  | k + 1, φ, μ, m, hne => by
    rw [Fin.foldl_succ,
      foldl_shareStep_xTarget_of_forall_ne p k (fun i ↦ φ i.succ) _ m (fun i ↦ hne i.succ)]
    refine shareStep_apply_of_ne (xZero_ne_xTarget n m).symm ?_ _ _
    intro h
    exact hne 0 (xTarget_injective n h).symm

private lemma prod_filter_lt_succ {k : ℕ} (f : Fin (k + 1) → ℝ) (j₀ : Fin k) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j < j₀.succ), f j) =
      f 0 * ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < j₀), f j.succ := by
  have hset : Finset.univ.filter (fun j : Fin (k + 1) ↦ j < j₀.succ) =
      insert 0
        ((Finset.univ.filter (fun j : Fin k ↦ j < j₀)).map
          ⟨Fin.succ, Fin.succ_injective k⟩) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i
      simp [Fin.succ_lt_succ_iff]
  rw [hset, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

private lemma foldl_shareStep_xTarget_of_eq {n : ℕ} (p : Fin (2 ^ n - 1) → ℝ) :
    ∀ (k : ℕ) (φ : Fin k → Fin (2 ^ n - 1)), Function.Injective φ →
      ∀ (μ : (Fin n → Bool) → ℝ) (i₀ : Fin k),
      Fin.foldl k (fun acc i ↦ shareStep (xZero n) (xTarget n (φ i)) (p (φ i)) acc) μ
        (xTarget n (φ i₀)) =
      μ (xTarget n (φ i₀)) +
        p (φ i₀) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i₀), (1 - p (φ j))) * μ (xZero n)
  | 0, _, _, _, i₀ => Fin.elim0 i₀
  | k + 1, φ, hinj, μ, i₀ => by
    rw [Fin.foldl_succ]
    refine Fin.cases ?_ ?_ i₀
    · rw [foldl_shareStep_xTarget_of_forall_ne p k (fun i ↦ φ i.succ) _ (φ 0)
        (fun i h ↦ Fin.succ_ne_zero i (hinj h)),
        shareStep_apply_right (xZero_ne_xTarget n (φ 0))]
      have hemp : Finset.univ.filter (fun j : Fin (k + 1) ↦ j < 0) = ∅ := by
        ext j
        simp
      rw [hemp, Finset.prod_empty, mul_one]
    · intro j₀
      have hne0 : φ 0 ≠ φ j₀.succ := fun h ↦ Fin.succ_ne_zero j₀ (hinj h).symm
      rw [foldl_shareStep_xTarget_of_eq p k (fun i ↦ φ i.succ)
        (hinj.comp (Fin.succ_injective k)) _ j₀,
        shareStep_apply_of_ne (xZero_ne_xTarget n (φ j₀.succ)).symm
          (fun h ↦ hne0 (xTarget_injective n h).symm),
        shareStep_apply_left, prod_filter_lt_succ]
      ring

private lemma iteratedSharing_eq (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) :
    iteratedSharing n p =
      Fin.foldl (2 ^ n - 1) (fun μ i ↦ shareStep (xZero n) (xTarget n i) (p i) μ)
        (Pi.single (xZero n) 1) :=
  rfl

/-- Closed-form product formula for the probability mass placed at the base configuration $x_0$
by `iteratedSharing n p`. -/
theorem iteratedSharing_xZero (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) :
    iteratedSharing n p (xZero n) = ∏ j : Fin (2 ^ n - 1), (1 - p j) := by
  rw [iteratedSharing_eq, foldl_shareStep_xZero]
  simp

/-- Closed-form product formula for the probability mass placed at the target configuration
$x_{i+1}$ by `iteratedSharing n p`. -/
theorem iteratedSharing_xTarget (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (i : Fin (2 ^ n - 1)) :
    iteratedSharing n p (xTarget n i) =
      p i * ∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j < i), (1 - p j) := by
  rw [iteratedSharing_eq]
  have h := foldl_shareStep_xTarget_of_eq p (2 ^ n - 1) id Function.injective_id
    (Pi.single (xZero n) 1) i
  simpa [Pi.single_apply, (xZero_ne_xTarget n i).symm] using h

private lemma iteratedSharing_tail_sum_nat (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) :
    ∀ d : ℕ, d ≤ 2 ^ n - 1 →
      iteratedSharing n p (xZero n) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ (2 ^ n - 1) - d ≤ m.1),
            iteratedSharing n p (xTarget n m) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < (2 ^ n - 1) - d), (1 - p j)
  | 0, _ => by
    have hemp : Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ (2 ^ n - 1) - 0 ≤ m.1) = ∅ := by
      ext m
      simp only [Nat.sub_zero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      exact m.2
    have huniv : Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < (2 ^ n - 1) - 0) =
        Finset.univ := by
      ext j
      simp
    rw [hemp, huniv, Finset.sum_empty, add_zero, iteratedSharing_xZero]
  | d + 1, hd => by
    have hlt : (2 ^ n - 1) - (d + 1) < 2 ^ n - 1 := by omega
    let i : Fin (2 ^ n - 1) := ⟨(2 ^ n - 1) - (d + 1), hlt⟩
    have hsum_split :
        Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ (2 ^ n - 1) - (d + 1) ≤ m.1) =
          insert i (Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ (2 ^ n - 1) - d ≤ m.1)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ (2 ^ n - 1) - d ≤ m.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, i]
      omega
    have hprod_split :
        Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < (2 ^ n - 1) - d) =
          insert i (Finset.univ.filter
            (fun j : Fin (2 ^ n - 1) ↦ j.1 < (2 ^ n - 1) - (d + 1))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
      omega
    have hnotmem_prod : i ∉ Finset.univ.filter
        (fun j : Fin (2 ^ n - 1) ↦ j.1 < (2 ^ n - 1) - (d + 1)) := by
      simp [i]
    have hfilter_i : Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j < i) =
        Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < (2 ^ n - 1) - (d + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i]
    rw [hsum_split, Finset.sum_insert hnotmem,
      ← add_assoc, add_comm (iteratedSharing n p (xZero n)), add_assoc,
      iteratedSharing_tail_sum_nat n p d (Nat.le_of_succ_le hd),
      hprod_split, Finset.prod_insert hnotmem_prod,
      iteratedSharing_xTarget, hfilter_i]
    ring

/-- At step `i`, the unshared mass remaining at $x_0$ together with all masses subsequently
distributed to $x_{m+1}$ ($m \ge i$) equals $\prod_{j < i} (1 - p_j)$. -/
theorem iteratedSharing_tail_sum (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (i : Fin (2 ^ n - 1)) :
    iteratedSharing n p (xZero n) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m),
          iteratedSharing n p (xTarget n m) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j < i), (1 - p j) := by
  have hd : (2 ^ n - 1) - i.1 ≤ 2 ^ n - 1 := Nat.sub_le _ _
  have hsub : (2 ^ n - 1) - ((2 ^ n - 1) - i.1) = i.1 := Nat.sub_sub_self (Nat.le_of_lt i.2)
  have h := iteratedSharing_tail_sum_nat n p ((2 ^ n - 1) - i.1) hd
  rw [hsub] at h
  have hsum_eq :
      Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i.1 ≤ m.1) =
        Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m) := by
    ext m
    simp
  have hprod_eq :
      Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < i.1) =
        Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j < i) := by
    ext j
    simp
  simpa [hsum_eq, hprod_eq] using h

private lemma sum_univ_config_eq (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, f x = f (xZero n) + ∑ m : Fin (2 ^ n - 1), f (xTarget n m) := by
  rw [← Equiv.sum_comp (enumConfig n)]
  have hpow : 2 ^ n = (2 ^ n - 1) + 1 := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  let e : Fin ((2 ^ n - 1) + 1) ≃ Fin (2 ^ n) := finCongr hpow.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  congr 1

private lemma sum_iteratedSharing (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) :
    ∑ x : Fin n → Bool, iteratedSharing n p x = 1 := by
  rw [sum_univ_config_eq]
  have hd : 2 ^ n - 1 ≤ 2 ^ n - 1 := le_refl _
  have h := iteratedSharing_tail_sum_nat n p (2 ^ n - 1) hd
  rw [Nat.sub_self] at h
  have huniv : Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ 0 ≤ m.1) = Finset.univ := by
    ext m
    simp
  have hemp : Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < 0) = ∅ := by
    ext j
    simp
  rw [huniv, hemp, Finset.prod_empty] at h
  exact h

end IteratedFormulas

/-! ### Bijection between `(0, 1)^M` and `Δ°` -/

section Bijection

/-- For every parameter vector `p ∈ openCube (2 ^ n - 1)`, `iteratedSharing n p` lies in
`Convexity.openSimplex (Fin n → Bool)`. -/
theorem iteratedSharing_mem_openSimplex {n : ℕ} {p : Fin (2 ^ n - 1) → ℝ}
    (hp : p ∈ openCube (2 ^ n - 1)) :
    iteratedSharing n p ∈ Convexity.openSimplex (Fin n → Bool) := by
  rw [mem_openCube_iff] at hp
  refine Convexity.mem_openSimplex_iff.mpr ⟨fun x ↦ ?_, sum_iteratedSharing n p⟩
  by_cases hx : x = xZero n
  · subst hx
    rw [iteratedSharing_xZero]
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hp j).2
  · obtain ⟨i, rfl⟩ := exists_xTarget_of_ne_xZero hx
    rw [iteratedSharing_xTarget]
    refine mul_pos (hp i).1 ?_
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hp j).2

private lemma invSharing_denom_pos {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) (i : Fin (2 ^ n - 1)) :
    0 < π (xZero n) +
      ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m), π (xTarget n m) := by
  have hpos := (Convexity.mem_openSimplex_iff.mp hπ).1
  refine add_pos_of_pos_of_nonneg (hpos (xZero n)) ?_
  exact Finset.sum_nonneg fun m _ ↦ (hpos (xTarget n m)).le

/-- For every strictly positive distribution `π ∈ Convexity.openSimplex (Fin n → Bool)`,
`invSharing n π` lies in the open unit hypercube `openCube (2 ^ n - 1)`. -/
theorem invSharing_mem_openCube {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) :
    invSharing n π ∈ openCube (2 ^ n - 1) := by
  rw [mem_openCube_iff]
  intro i
  have hpos := (Convexity.mem_openSimplex_iff.mp hπ).1
  have hdenom := invSharing_denom_pos hπ i
  refine ⟨div_pos (hpos (xTarget n i)) hdenom, (div_lt_one hdenom).mpr ?_⟩
  have hmem : i ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m) := by simp
  have hle : π (xTarget n i) ≤
      ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m), π (xTarget n m) :=
    Finset.single_le_sum (fun m _ ↦ (hpos (xTarget n m)).le) hmem
  linarith [hpos (xZero n)]

/-- Left inverse identity: `invSharing n (iteratedSharing n p) = p` on `openCube (2 ^ n - 1)`. -/
theorem invSharing_iteratedSharing {n : ℕ} {p : Fin (2 ^ n - 1) → ℝ}
    (hp : p ∈ openCube (2 ^ n - 1)) :
    invSharing n (iteratedSharing n p) = p := by
  rw [mem_openCube_iff] at hp
  ext i
  rw [invSharing_def, iteratedSharing_xTarget, iteratedSharing_tail_sum]
  have hprod_ne :
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j < i), (1 - p j) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hp j).2).ne'
  exact mul_div_cancel_right₀ (p i) hprod_ne

private noncomputable def tailMassNat (n : ℕ) (π : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ :=
  π (xZero n) +
    ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ k ≤ m.1), π (xTarget n m)

private lemma tailMassNat_zero {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) :
    tailMassNat n π 0 = 1 := by
  unfold tailMassNat
  have huniv : Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ 0 ≤ m.1) = Finset.univ := by
    ext m
    simp
  rw [huniv, ← sum_univ_config_eq]
  exact (Convexity.mem_openSimplex_iff.mp hπ).2

private lemma tailMassNat_top (n : ℕ) (π : (Fin n → Bool) → ℝ) :
    tailMassNat n π (2 ^ n - 1) = π (xZero n) := by
  unfold tailMassNat
  have hemp : Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ 2 ^ n - 1 ≤ m.1) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    exact m.2
  rw [hemp, Finset.sum_empty, add_zero]

private lemma tailMassNat_eq_add (n : ℕ) (π : (Fin n → Bool) → ℝ) (j : Fin (2 ^ n - 1)) :
    tailMassNat n π j.1 = π (xTarget n j) + tailMassNat n π (j.1 + 1) := by
  unfold tailMassNat
  have hsplit :
      Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ j.1 ≤ m.1) =
        insert j (Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ j.1 + 1 ≤ m.1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : j ∉ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ j.1 + 1 ≤ m.1) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

private lemma tailMassNat_pos {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) (k : ℕ) :
    0 < tailMassNat n π k := by
  have hpos := (Convexity.mem_openSimplex_iff.mp hπ).1
  refine add_pos_of_pos_of_nonneg (hpos (xZero n)) ?_
  exact Finset.sum_nonneg fun m _ ↦ (hpos (xTarget n m)).le

private lemma prod_one_sub_invSharing {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) :
    ∀ k : ℕ, k ≤ 2 ^ n - 1 →
      (∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < k),
        (1 - invSharing n π j)) = tailMassNat n π k
  | 0, _ => by
    have hemp : Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < 0) = ∅ := by
      ext j
      simp
    rw [hemp, Finset.prod_empty, tailMassNat_zero hπ]
  | k + 1, hk => by
    let j₀ : Fin (2 ^ n - 1) := ⟨k, hk⟩
    have hsplit :
        Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < k + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
      omega
    have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < k) := by
      simp [j₀]
    have hinv : invSharing n π j₀ = π (xTarget n j₀) / tailMassNat n π k := by
      rw [invSharing_def]
      congr 1
    have hden_ne : tailMassNat n π k ≠ 0 := (tailMassNat_pos hπ k).ne'
    have hstep : 1 - invSharing n π j₀ = tailMassNat n π (k + 1) / tailMassNat n π k := by
      rw [hinv, one_sub_div hden_ne]
      congr 1
      have hrec := tailMassNat_eq_add n π j₀
      dsimp [j₀] at hrec
      linarith
    rw [hsplit, Finset.prod_insert hnotmem,
      prod_one_sub_invSharing hπ k (Nat.le_of_succ_le hk), hstep,
      div_mul_cancel₀ _ hden_ne]

/-- Right inverse identity: `iteratedSharing n (invSharing n π) = π` on
`Convexity.openSimplex (Fin n → Bool)`. -/
theorem iteratedSharing_invSharing {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) :
    iteratedSharing n (invSharing n π) = π := by
  ext x
  by_cases hx : x = xZero n
  · subst hx
    rw [iteratedSharing_xZero]
    have huniv : Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < 2 ^ n - 1) = Finset.univ := by
      ext j
      simp
    have hprod := prod_one_sub_invSharing hπ (2 ^ n - 1) (le_refl _)
    rw [huniv, tailMassNat_top] at hprod
    exact hprod
  · obtain ⟨i, rfl⟩ := exists_xTarget_of_ne_xZero hx
    rw [iteratedSharing_xTarget]
    have hfilter :
        Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j < i) =
          Finset.univ.filter (fun j : Fin (2 ^ n - 1) ↦ j.1 < i.1) := by
      ext j
      simp
    rw [hfilter, prod_one_sub_invSharing hπ i.1 (Nat.le_of_lt i.2), invSharing_def]
    have hden_eq :
        π (xZero n) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m), π (xTarget n m) =
          tailMassNat n π i.1 := by
      congr 1
    rw [hden_eq]
    exact div_mul_cancel₀ _ (tailMassNat_pos hπ i.1).ne'

end Bijection

/-! ### Continuity and homeomorphism `(0, 1)^M ≃ₜ Δ°` -/

section Homeomorph

/-- The iterated sharing map `iteratedSharing n : (Fin (2 ^ n - 1) → ℝ) → (Fin n → Bool) → ℝ` is
continuous everywhere. -/
theorem continuous_iteratedSharing (n : ℕ) :
    Continuous (iteratedSharing n) := by
  refine continuous_pi fun x ↦ ?_
  by_cases hx : x = xZero n
  · subst hx
    simp_rw [iteratedSharing_xZero]
    exact continuous_finsetProd _ fun j _ ↦ continuous_const.sub (continuous_apply j)
  · obtain ⟨i, rfl⟩ := exists_xTarget_of_ne_xZero hx
    simp_rw [iteratedSharing_xTarget]
    refine (continuous_apply i).mul ?_
    exact continuous_finsetProd _ fun j _ ↦ continuous_const.sub (continuous_apply j)

/-- The inverse sharing map `invSharing n` is continuous on
`Convexity.openSimplex (Fin n → Bool)`. -/
theorem continuousOn_invSharing (n : ℕ) :
    ContinuousOn (invSharing n) (Convexity.openSimplex (Fin n → Bool)) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hnum :
      ContinuousOn (fun π : (Fin n → Bool) → ℝ ↦ π (xTarget n i))
        (Convexity.openSimplex (Fin n → Bool)) :=
    (continuous_apply (xTarget n i)).continuousOn
  have hden : ContinuousOn
      (fun π : (Fin n → Bool) → ℝ ↦
        π (xZero n) + ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ n - 1) ↦ i ≤ m), π (xTarget n m))
      (Convexity.openSimplex (Fin n → Bool)) := by
    refine ((continuous_apply (xZero n)).add ?_).continuousOn
    exact continuous_finsetSum _ fun m _ ↦ continuous_apply (xTarget n m)
  exact ContinuousOn.div₀ hnum hden fun π hπ ↦ (invSharing_denom_pos hπ i).ne'

/-- The Sutskever–Hinton probability-sharing homeomorphism
$\Phi : (0, 1)^{2^n - 1} \simeq_t \Delta^\circ$. -/
noncomputable def sharingHomeomorph (n : ℕ) :
    openCube (2 ^ n - 1) ≃ₜ Convexity.openSimplex (Fin n → Bool) where
  toFun p := ⟨iteratedSharing n p.1, iteratedSharing_mem_openSimplex p.2⟩
  invFun π := ⟨invSharing n π.1, invSharing_mem_openCube π.2⟩
  left_inv p := Subtype.ext (invSharing_iteratedSharing p.2)
  right_inv π := Subtype.ext (iteratedSharing_invSharing π.2)
  continuous_toFun :=
    (continuous_iteratedSharing n).comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun :=
    (continuousOn_invSharing n).comp_continuous continuous_subtype_val (fun π ↦ π.2)
      |>.subtype_mk _

end Homeomorph

end Papers.arxiv_2609_05572
