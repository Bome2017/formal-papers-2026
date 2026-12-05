module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21243.Defs
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Optimization.Combinatorial.LovaszFractional
import PaperLib.Optimization.Combinatorial.SubmodularSampling
import Mathlib.Analysis.Convex.Combination

/-!
# Analytic, Polyhedral, and Measurability Properties of the Lovász Extension

Lovász extension properties (`arXiv:2601.21243v5`) under standard Lean axioms:
* Chain convex-combination & Choquet layer-cake identities.
* Convexity, affine pieces, homogeneity (`f ∅ = 0`), min equalities, and convex-hull minimizers
  (`\label{lm:lmlova}` (i)–(v)).
* Convex-concave `lovaszKernel`, `sSup` integral, and Lipschitz/continuity.
* Maximal-chain greedy subgradients, Borel measurability, and `min {L_{0x}, 4M}` bounds.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2601_21243

/-! ### Chain convex-combination & Choquet layer-cake representations -/

section ChainAndLayerCake

private lemma sum_ite_le_sub_add_last {d : ℕ} (u : Fin (d + 1) → ℝ) (k : Fin (d + 1)) :
    (∑ j : Fin d, if k.val ≤ j.val then u j.castSucc - u j.succ else 0) +
      u (Fin.last d) = u k := by
  induction d with
  | zero => obtain rfl : k = 0 := Fin.eq_zero k; simp
  | succ m ih =>
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp only [Fin.val_last]
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add]
    · rw [Fin.sum_univ_castSucc]
      have hr : r.castSucc.val ≤ (Fin.last m).val := Nat.le_of_lt_succ r.isLt
      simp only [hr, ↓reduceIte, show (Fin.last m).succ = Fin.last (m + 1) from rfl]
      rw [Finset.sum_congr rfl fun j _ ↦ by
        simp only [Fin.val_castSucc]; rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]]
      linarith [ih (fun t : Fin (m + 1) ↦ u t.castSucc) r]

/-- Every `x : EuclideanSpace ℝ (Fin (d + 1))` expands along `σ : Fin (d + 1) ≃ Fin (d + 1)` as
an affine combination of `{0, 1}`-indicators of `chainPrefix σ`. -/
theorem eq_sum_smul_indicatorLp_chainPrefix {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1)))
    (σ : Fin (d + 1) ≃ Fin (d + 1)) :
    x = (1 - x (σ 0)) • indicatorLp (∅ : Finset (Fin (d + 1))) +
      (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) •
        indicatorLp (chainPrefix σ j.castSucc.succ)) +
      x (σ (Fin.last d)) • indicatorLp Finset.univ := by
  ext i
  have hsum : WithLp.ofLp (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) •
      indicatorLp (chainPrefix σ j.castSucc.succ)) i = ∑ j : Fin d,
      (x (σ j.castSucc) - x (σ j.succ)) * indicatorLp (chainPrefix σ j.castSucc.succ) i := by
    simp [Finset.sum_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, indicatorLp_empty, smul_zero, zero_add, hsum,
    indicatorLp_apply, Finset.mem_univ, ↓reduceIte, mul_one, mem_chainPrefix_iff, Fin.val_succ,
    Fin.val_castSucc, Nat.lt_succ_iff, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ (by split_ifs <;> simp :
    (x (σ j.castSucc) - x (σ j.succ)) * (if (σ.symm i).val ≤ j.val then (1 : ℝ) else 0) =
      if (σ.symm i).val ≤ j.val then x (σ j.castSucc) - x (σ j.succ) else 0)]
  simpa only [Equiv.apply_symm_apply] using
    (sum_ite_le_sub_add_last (fun k : Fin (d + 1) ↦ x (σ k)) (σ.symm i)).symm

/-- Chain convex-combination formula for `setFnLovasz f x` along any
nonincreasing enumeration `σ : Fin (d + 1) ≃ Fin (d + 1)` of `x`. -/
theorem setFnLovasz_eq_sum_chainPrefix {d : ℕ} (f : Finset (Fin (d + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} {σ : Fin (d + 1) ≃ Fin (d + 1)}
    (hxσ : Antitone (fun i ↦ x (σ i))) :
    setFnLovasz f x = (1 - x (σ 0)) * f ∅ +
      (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) * f (chainPrefix σ j.castSucc.succ)) +
      x (σ (Fin.last d)) * f Finset.univ := by
  rw [setFnLovasz_def, add_comm]
  exact lovaszExtension_add_empty_eq_sum_chainPrefix f (x := WithLp.ofLp x) hxσ

/-- For `x ∈ unitHypercube n`, there is a monotone chain `A` with nonnegative weights summing to
`1` representing both `x` and `setFnLovasz f x`. -/
theorem exists_chain_convexComb_unitHypercube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unitHypercube n) :
    ∃ (k : ℕ) (w : Fin (k + 1) → ℝ) (A : Fin (k + 1) → Finset (Fin n)),
      Monotone A ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ x = ∑ i, w i • indicatorLp (A i) ∧
        ∀ f : Finset (Fin n) → ℝ, setFnLovasz f x = ∑ i, w i * f (A i) := by
  cases n with
  | zero =>
    exact ⟨0, fun _ ↦ 1, fun _ ↦ ∅, fun _ _ _ ↦ le_rfl, fun _ ↦ zero_le_one, by simp,
      by ext i; exact Fin.elim0 i, fun f ↦ by rw [Subsingleton.elim x 0, setFnLovasz_zero]; simp⟩
  | succ d =>
    let σ := Tuple.sortDesc (WithLp.ofLp x)
    have hxσ : Antitone (fun i ↦ x (σ i)) := Tuple.antitone_sortDesc (WithLp.ofLp x)
    let w : Fin (d + 2) → ℝ := Fin.cons (1 - x (σ 0))
      (Fin.snoc (fun j : Fin d ↦ x (σ j.castSucc) - x (σ j.succ)) (x (σ (Fin.last d))))
    let A : Fin (d + 2) → Finset (Fin (d + 1)) := fun i ↦ chainPrefix σ i
    have hsum_fn : ∀ {M : Type} [AddCommGroup M] (φ : Fin (d + 2) → ℝ → M),
        ∑ i : Fin (d + 2), φ i (w i) = φ 0 (1 - x (σ 0)) +
          (∑ j : Fin d, φ j.castSucc.succ (x (σ j.castSucc) - x (σ j.succ))) +
          φ (Fin.last (d + 1)) (x (σ (Fin.last d))) := fun φ ↦ by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp [w, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last,
        add_assoc]
    refine ⟨d + 1, w, A, chainPrefix_mono σ, fun i ↦ ?_, ?_, ?_, fun f ↦ ?_⟩
    · refine Fin.cases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i <;> dsimp only [w]
      · simpa using sub_nonneg.mpr (mem_unitHypercube_iff.mp hx (σ 0)).2
      · simpa using (mem_unitHypercube_iff.mp hx (σ (Fin.last d))).1
      · simpa using sub_nonneg.mpr (hxσ (Fin.le_iff_val_le_val.mpr (by simp)))
    · rw [hsum_fn (fun _ c ↦ c)]
      have htel := sum_ite_le_sub_add_last (fun k : Fin (d + 1) ↦ x (σ k)) 0
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte] at htel; linarith
    · rw [hsum_fn (fun i c ↦ c • indicatorLp (A i))]; dsimp only [A]
      rw [chainPrefix_zero, chainPrefix_last, ← eq_sum_smul_indicatorLp_chainPrefix]
    · rw [hsum_fn (fun i c ↦ c * f (A i))]; dsimp only [A]
      rw [chainPrefix_zero, chainPrefix_last, ← setFnLovasz_eq_sum_chainPrefix f hxσ]

/-- The strict upper-level integrand `t ↦ f (levelSet x t)` is interval integrable on `a..b`. -/
theorem intervalIntegrable_levelSet {n : ℕ} (f : Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ f (levelSet x t)) volume a b := by
  rw [show (fun t ↦ f (levelSet x t)) = fun t ↦ f (Finset.univ.filter fun e ↦
    t < WithLp.ofLp x e) from funext fun t ↦ congrArg f (levelSet_def x t)]
  exact Optimization.intervalIntegrable_filter_lt f (WithLp.ofLp x) a b

/-- **Choquet layer-cake expectation identity**: for
every `x ∈ unitHypercube n`, `setFnLovasz f x = ∫ t in (0 : ℝ)..1, f (levelSet x t)`. -/
theorem setFnLovasz_eq_intervalIntegral {n : ℕ} (f : Finset (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n) :
    setFnLovasz f x = ∫ t in (0 : ℝ)..1, f (levelSet x t) := by
  rw [setFnLovasz_eq_sub_const]
  have hx' := mem_unitHypercube_iff.mp hx
  have hlov := Optimization.lovaszExtension_eq_intervalIntegral_of_bounds
    (f := fun S ↦ f S - f ∅) (sub_self (f ∅)) (x := WithLp.ofLp x) (a := 0) (b := 1)
    zero_le_one (fun e ↦ (hx' e).1) (fun e ↦ (hx' e).2)
  simp only [mul_zero, add_zero, ← levelSet_def] at hlov
  rw [hlov, intervalIntegral.integral_sub (intervalIntegrable_levelSet f x 0 1)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

/-- Layer-cake expectation identity for `lovaszKernel`. -/
theorem lovaszKernel_eq_intervalIntegral {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n) (y : EuclideanSpace ℝ (Fin m)) :
    lovaszKernel f x y = ∫ t in (0 : ℝ)..1, f (levelSet x t) y := by
  rw [lovaszKernel_def, setFnLovasz_eq_intervalIntegral (fun S ↦ f S y) hx]

end ChainAndLayerCake

/-! ### Fundamental properties of the Lovász extension -/

section LovaszPropertiesSection

/-- **Lemma `lm:lmlova` (i)**: if `f` is submodular, `setFnLovasz f` is convex on `Set.univ`. -/
theorem convexOn_setFnLovasz_of_isSubmodular {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : TauCeti.IsSubmodular f) : ConvexOn ℝ Set.univ (setFnLovasz f) := by
  have hf₀ : TauCeti.IsSubmodular (fun S ↦ f S - f ∅) := by
    rw [TauCeti.isSubmodular_def]; intro S T; linarith [hf.apply S T]
  have hlin := (hf₀.convexOn_lovaszExtension (sub_self _)).comp_linearMap
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  refine ((convexOn_const (f ∅) convex_univ).add hlin).congr fun x _ ↦ ?_
  simp only [Pi.add_apply, Function.comp_apply, setFnLovasz_eq_sub_const]; rfl

/-- **Lemma `lm:lmlova` (ii)**: `setFnLovasz f` is affine on `{x | Antitone (x ∘ σ)}`. -/
theorem setFnLovasz_eq_on_permCone {n : ℕ} (f : Finset (Fin n) → ℝ)
    {σ : Fin n ≃ Fin n} {x : EuclideanSpace ℝ (Fin n)} (hx : Antitone (fun i ↦ x (σ i))) :
    setFnLovasz f x = f ∅ + ∑ i : Fin n, x i * (WithLp.toLp 2 (greedyVec f σ)) i := by
  rw [setFnLovasz_def, lovaszExtension_eq_sum_greedyVec f (w := WithLp.ofLp x) hx]

/-- Inner-product form of `setFnLovasz_eq_on_permCone` on a permutation cone. -/
theorem setFnLovasz_eq_add_inner_on_permCone {n : ℕ} (f : Finset (Fin n) → ℝ)
    {σ : Fin n ≃ Fin n} {x : EuclideanSpace ℝ (Fin n)} (hx : Antitone (fun i ↦ x (σ i))) :
    setFnLovasz f x = f ∅ + ⟪WithLp.toLp 2 (greedyVec f σ), x⟫_ℝ := by
  rw [setFnLovasz_eq_on_permCone f hx, PiLp.inner_apply]; congr 1

/-- Each permutation cone `{x : EuclideanSpace ℝ (Fin n) | Antitone (x ∘ σ)}` is closed. -/
theorem isClosed_permCone {n : ℕ} (σ : Fin n ≃ Fin n) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | Antitone (fun i ↦ x (σ i))} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | Antitone (fun i ↦ x (σ i))} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x | x (σ j) ≤ x (σ i)} by ext x; simp [Antitone]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (PiLp.continuous_apply 2 _ (σ j)) (PiLp.continuous_apply 2 _ (σ i))

/-- Each permutation cone `{x : EuclideanSpace ℝ (Fin n) | Antitone (x ∘ σ)}` is convex. -/
theorem convex_permCone {n : ℕ} (σ : Fin n ≃ Fin n) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | Antitone (fun i ↦ x (σ i))} :=
  fun _ hx _ hy _ _ ha hb _ _ _ hij ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha)
      (mul_le_mul_of_nonneg_left (hy hij) hb)

/-- **Lemma `lm:lmlova` (iii)**: when `f ∅ = 0`, `setFnLovasz f` is positively homogeneous. -/
theorem setFnLovasz_smul_nonneg_of_map_empty {n : ℕ} {f : Finset (Fin n) → ℝ} (hf0 : f ∅ = 0)
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin n)) :
    setFnLovasz f (c • x) = c * setFnLovasz f x := by
  rw [setFnLovasz_def, setFnLovasz_def, hf0, zero_add, zero_add]
  exact lovaszExtension_smul_nonneg f hc (WithLp.ofLp x)

/-- Sharpness of Lemma `lm:lmlova` (iii): positive homogeneity fails when `f ∅ ≠ 0`. -/
theorem exists_setFnLovasz_smul_ne_of_map_empty_ne_zero :
    ∃ (f : Finset (Fin 1) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      0 < c ∧ setFnLovasz f (c • x) ≠ c * setFnLovasz f x :=
  ⟨fun _ ↦ 1, 2, 0, two_pos, by rw [smul_zero, setFnLovasz_zero]; norm_num⟩

/-- Case-1 counterexample to `\label{lm:lmlova}` item `(iii)` (`mm_subm_conc.tex:892`,
`arXiv:2601.21243v5`) under all standing hypotheses when `f ∅ ≠ 0`. -/
theorem exists_not_posHomog_setFnLovasz :
    ∃ (f : Finset (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
      TauCeti.IsSubmodular f ∧ x ∈ unitHypercube 1 ∧ c • x ∈ unitHypercube 1 ∧
        0 < c ∧ setFnLovasz f (c • x) ≠ c * setFnLovasz f x := by
  refine ⟨fun _ ↦ 1, 0, 2, ?_, zero_mem_unitHypercube 1, ?_, by norm_num, ?_⟩
  · rw [TauCeti.isSubmodular_def]; intro S T; norm_num
  · simpa only [smul_zero] using zero_mem_unitHypercube 1
  · simp only [smul_zero, setFnLovasz_zero]; norm_num

private lemma exists_isMinOn_finset (n : ℕ) (f : Finset (Fin n) → ℝ) :
    ∃ S : Finset (Fin n), IsMinOn f Set.univ S := by
  obtain ⟨S, _, hS⟩ := (Finset.univ : Finset (Finset (Fin n))).exists_min_image f
    ⟨∅, Finset.mem_univ ∅⟩
  exact ⟨S, fun T _ ↦ hS T (Finset.mem_univ T)⟩

/-- For `S` minimizing `f`, `f S ≤ setFnLovasz f x` on `unitHypercube n`. -/
theorem map_le_setFnLovasz_of_isMinOn {n : ℕ} {f : Finset (Fin n) → ℝ} {S : Finset (Fin n)}
    (hS : IsMinOn f Set.univ S) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n) :
    f S ≤ setFnLovasz f x := by
  obtain ⟨k, w, A, _, hw0, hw1, _, hval⟩ := exists_chain_convexComb_unitHypercube hx
  rw [hval f]
  calc f S = ∑ i, w i * f S := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i, w i * f (A i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hS (Set.mem_univ (A i))) (hw0 i)

/-- **Lemma `lm:lmlova` (iv), indicator form**: discrete minimum equals indicator minimum. -/
theorem sInf_setFnLovasz_indicator_eq {n : ℕ} (f : Finset (Fin n) → ℝ) :
    sInf ((fun S ↦ f S) '' Set.univ) =
      sInf ((fun x ↦ setFnLovasz f x) '' (indicatorLp '' Set.univ)) := by
  rw [← Set.image_comp]
  exact congrArg sInf (Set.image_congr fun S _ ↦ (setFnLovasz_indicator f S).symm)

/-- **Lemma `lm:lmlova` (iv), hypercube form**: discrete minimum equals `unitHypercube` inf. -/
theorem sInf_setFnLovasz_unitHypercube_eq {n : ℕ} (f : Finset (Fin n) → ℝ) :
    sInf ((fun S ↦ f S) '' Set.univ) = sInf ((fun x ↦ setFnLovasz f x) '' unitHypercube n) := by
  obtain ⟨S, hS⟩ := exists_isMinOn_finset n f
  have hL1 : IsLeast ((fun S ↦ f S) '' Set.univ) (f S) :=
    ⟨⟨S, Set.mem_univ S, rfl⟩, by rintro _ ⟨T, _, rfl⟩; exact hS (Set.mem_univ T)⟩
  have hL2 : IsLeast ((fun x ↦ setFnLovasz f x) '' unitHypercube n) (f S) :=
    ⟨⟨indicatorLp S, indicatorLp_mem_unitHypercube S, setFnLovasz_indicator f S⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact map_le_setFnLovasz_of_isMinOn hS hx⟩
  rw [hL1.csInf_eq, hL2.csInf_eq]

/-- Lower envelope equality `discretePhiUnder f y = inf_{x ∈ [0,1]^n} f^L(x, y)`. -/
theorem discretePhiUnder_eq_sInf_lovaszKernel {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    discretePhiUnder f y = sInf ((fun x ↦ lovaszKernel f x y) '' unitHypercube n) := by
  rw [discretePhiUnder_def, sInf_setFnLovasz_unitHypercube_eq (fun S ↦ f S y)]
  exact congrArg sInf (Set.image_congr fun x _ ↦ (lovaszKernel_def f x y).symm)

/-- **Lemma `lm:lmlova` (v)**: for submodular `f`, minimizers of `setFnLovasz f` on
`unitHypercube n` equal the convex hull of `{0, 1}`-indicators of discrete minimizers of `f`. -/
theorem minimizers_unitHypercube_eq_convexHull {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : TauCeti.IsSubmodular f) :
    {x ∈ unitHypercube n | IsMinOn (setFnLovasz f) (unitHypercube n) x} =
      convexHull ℝ {v | ∃ S : Finset (Fin n), IsMinOn f Set.univ S ∧ v = indicatorLp S} := by
  refine Set.Subset.antisymm (fun x ⟨hx, hx_min⟩ ↦ ?_) (convexHull_min ?_ ?_)
  · obtain ⟨k, w, A, _, hw0, hw1, hx_eq, hval⟩ := exists_chain_convexComb_unitHypercube hx
    have hle : ∀ i, setFnLovasz f x ≤ f (A i) := fun i ↦ by
      rw [← setFnLovasz_indicator f (A i)]; exact hx_min (indicatorLp_mem_unitHypercube (A i))
    have hsum0 : ∑ i : Fin (k + 1), w i * (f (A i) - setFnLovasz f x) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hval f, sub_self]
    have hzero : ∀ i, 0 < w i → f (A i) = setFnLovasz f x := fun i hi ↦ by
      have hm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hw0 j) (sub_nonneg.mpr (hle j))).mp hsum0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hm with hwi | hdiff <;> [exact absurd hwi hi.ne'; linarith]
    let t : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ 0 < w i
    have hsum_t : ∀ {M : Type} [AddCommMonoid M] (φ : Fin (k + 1) → M),
        (∀ i, w i = 0 → φ i = 0) → (∑ i : ↥t, φ i.1) = ∑ i : Fin (k + 1), φ i := fun φ h0 ↦ by
      rw [Finset.sum_coe_sort t φ, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rcases lt_or_eq_of_le (hw0 i) with hi | hi <;> [simp [hi]; simp [← hi, h0 i hi.symm]]
    refine mem_convexHull_of_exists_fintype (fun i : ↥t ↦ w i.1)
      (fun i : ↥t ↦ indicatorLp (A i.1)) (fun i ↦ hw0 i.1)
      (by rw [hsum_t w (fun _ h ↦ h), hw1]) (fun i ↦ ⟨A i.1, fun S _ ↦ ?_, rfl⟩)
      (by rw [hsum_t (fun i ↦ w i • indicatorLp (A i)) (fun _ h ↦ by simp [h]), ← hx_eq])
    change f (A i.1) ≤ f S
    rw [hzero i.1 (Finset.mem_filter.mp i.2).2, ← setFnLovasz_indicator f S]
    exact hx_min (indicatorLp_mem_unitHypercube S)
  · rintro _ ⟨S, hS, rfl⟩; exact ⟨indicatorLp_mem_unitHypercube S, fun y hy ↦ by
      rw [setFnLovasz_indicator]; exact map_le_setFnLovasz_of_isMinOn hS hy⟩
  · have hconv_fn := convexOn_setFnLovasz_of_isSubmodular hf
    intro x ⟨hx, hxmin⟩ y ⟨hy, hymin⟩ a b ha hb hab
    refine ⟨convex_unitHypercube n hx hy ha hb hab, fun z hz ↦ ?_⟩
    have hle := hconv_fn.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hle
    calc setFnLovasz f (a • x + b • y) ≤ a * setFnLovasz f x + b * setFnLovasz f y := hle
      _ ≤ a * setFnLovasz f z + b * setFnLovasz f z := add_le_add
          (mul_le_mul_of_nonneg_left (hxmin hz) ha) (mul_le_mul_of_nonneg_left (hymin hz) hb)
      _ = setFnLovasz f z := by rw [← add_mul, hab, one_mul]

/-- **Lemma `lm:lmlova` (v), `{0,1}`-minimizer form**: minimizers of `setFnLovasz f` on
`unitHypercube n` equal the convex hull of minimizers of `setFnLovasz f` over `{0, 1}`-vectors. -/
theorem minimizers_unitHypercube_eq_convexHull_indicators {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : TauCeti.IsSubmodular f) :
    {x ∈ unitHypercube n | IsMinOn (setFnLovasz f) (unitHypercube n) x} =
      convexHull ℝ {v ∈ indicatorLp '' Set.univ |
        IsMinOn (setFnLovasz f) (indicatorLp '' Set.univ) v} := by
  rw [minimizers_unitHypercube_eq_convexHull hf]
  refine congrArg (convexHull ℝ) (Set.ext fun v ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, Set.mem_univ S, rfl⟩, by rintro _ ⟨T, _, rfl⟩; simpa using hS (Set.mem_univ T)⟩
  · rintro ⟨⟨S, _, rfl⟩, hmin⟩
    exact ⟨S, fun T _ ↦ by simpa using hmin ⟨T, Set.mem_univ T, rfl⟩, rfl⟩

end LovaszPropertiesSection

/-! ### Convex-concave Lovász kernel, Lipschitz bounds & continuity -/

section LovaszKernelProperties

/-- **Lemma `lm:xylova` (convexity in `x`)**: under `IsSubmodularConcave f`,
`x ↦ lovaszKernel f x y` is convex on `Set.univ` for every `y`. -/
theorem convexOn_lovaszKernel {n m : ℕ} {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun x ↦ lovaszKernel f x y) := by
  rw [show (fun x ↦ lovaszKernel f x y) = setFnLovasz (fun S ↦ f S y) from
    funext fun x ↦ lovaszKernel_def f x y]
  exact convexOn_setFnLovasz_of_isSubmodular ((isSubmodularConcave_iff.mp hf).1 y)

/-- **Lemma `lm:xylova` (concavity in `y`)**: under `IsSubmodularConcave f`, for
`x ∈ unitHypercube n`, `y ↦ lovaszKernel f x y` is concave on `Set.univ`. -/
theorem concaveOn_lovaszKernel {n m : ℕ} {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n) :
    ConcaveOn ℝ Set.univ (fun y ↦ lovaszKernel f x y) := by
  obtain ⟨k, w, A, _, hw0, _, _, hval⟩ := exists_chain_convexComb_unitHypercube hx
  rw [show (fun y ↦ lovaszKernel f x y) = fun y ↦ ∑ i : Fin (k + 1), w i * f (A i) y from
    funext fun y ↦ by rw [lovaszKernel_def, hval (fun S ↦ f S y)]]
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hconc := ((isSubmodularConcave_iff.mp hf).2 (A i)).2 (Set.mem_univ y₁) (Set.mem_univ y₂)
    ha hb hab
  simp only [smul_eq_mul] at hconc
  linarith [mul_le_mul_of_nonneg_left hconc (hw0 i)]

/-- **Lemma `lm:xylova` (`sSup` integral identity)**: for `x ∈ unitHypercube n`, maximizing
`lovaszKernel f x y` over `Y` equals maximizing `∫ t in 0..1, f (levelSet x t) y` over `Y`. -/
theorem sSup_lovaszKernel_eq_sSup_intervalIntegral {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n) (Y : Set (EuclideanSpace ℝ (Fin m))) :
    sSup ((fun y ↦ lovaszKernel f x y) '' Y) =
      sSup ((fun y ↦ ∫ t in (0 : ℝ)..1, f (levelSet x t) y) '' Y) :=
  congrArg sSup (Set.image_congr fun y _ ↦ lovaszKernel_eq_intervalIntegral f hx y)

private lemma abs_sub_le_of_cover_closed {ι : Type*}
    (s : Finset ι) (A : ι → Set ℝ) (hA_cl : ∀ i ∈ s, IsClosed (A i)) {h : ℝ → ℝ} {M : ℝ}
    (hh : ∀ i ∈ s, ∀ u ∈ A i, ∀ v ∈ A i, |h u - h v| ≤ M * |u - v|) :
    ∀ a b : ℝ, a ≤ b → (∀ t ∈ Set.Icc a b, ∃ i ∈ s, t ∈ A i) → |h b - h a| ≤ M * (b - a) := by
  classical
  suffices H : ∀ (m : ℕ) (s : Finset ι), s.card = m → (∀ i ∈ s, IsClosed (A i)) →
      (∀ i ∈ s, ∀ u ∈ A i, ∀ v ∈ A i, |h u - h v| ≤ M * |u - v|) →
      ∀ a b : ℝ, a ≤ b → (∀ t ∈ Set.Icc a b, ∃ i ∈ s, t ∈ A i) → |h b - h a| ≤ M * (b - a) from
    H s.card s rfl hA_cl hh
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hcard hcl hh' a b hab hcov
    obtain ⟨i, hi, ha⟩ := hcov a ⟨le_rfl, hab⟩
    let S : Set ℝ := A i ∩ Set.Icc a b; have hS : BddAbove S := ⟨b, fun _ ht ↦ ht.2.2⟩
    let c : ℝ := sSup S; have hac : a ≤ c := le_csSup hS ⟨ha, le_rfl, hab⟩
    have hcb : c ≤ b := csSup_le ⟨a, ha, le_rfl, hab⟩ fun _ ht ↦ ht.2.2
    have hc : c ∈ S := ((hcl i hi).inter isClosed_Icc).csSup_mem ⟨a, ha, le_rfl, hab⟩ hS
    have hca : |h c - h a| ≤ M * (c - a) := by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hac)] using hh' i hi c hc.1 a ha
    rcases eq_or_lt_of_le hcb with hc_eq | hlt
    · simpa [hc_eq] using hca
    · have hgt_mem : ∀ t, c < t → t ≤ b → ∃ j ∈ s.erase i, t ∈ A j := fun t hct htb ↦ by
        have hnot : t ∉ A i := fun hm ↦ hct.not_ge (le_csSup hS ⟨hm, hac.trans hct.le, htb⟩)
        obtain ⟨j, hj, hjm⟩ := hcov t ⟨hac.trans hct.le, htb⟩
        exact ⟨j, Finset.mem_erase.mpr ⟨fun hij ↦ hnot (hij ▸ hjm), hj⟩, hjm⟩
      have hcov_cb : ∀ t ∈ Set.Icc c b, ∃ j ∈ s.erase i, t ∈ A j := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hct
        · let seq : ℕ → ℝ := fun k ↦ c + (b - c) / ((k : ℝ) + 1)
          have hseq : ∀ k : ℕ, seq k ∈ ⋃ j : ↥(s.erase i), A j.1 := fun k ↦ by
            have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            obtain ⟨j, hj, hjm⟩ := hgt_mem (seq k)
              (by dsimp [seq]; linarith [div_pos (sub_pos.mpr hlt) hk0])
              (by dsimp [seq]; linarith [div_le_self (sub_nonneg.mpr hlt.le) hk1])
            exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hjm⟩
          have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
            tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop
          have htend : Tendsto seq atTop (𝓝 c) := by
            simpa [seq] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnat)
          obtain ⟨⟨j, hj⟩, hc_in⟩ := Set.mem_iUnion.mp ((isClosed_iUnion_of_finite fun j :
            ↥(s.erase i) ↦ hcl j.1 (Finset.mem_of_mem_erase j.2)).mem_of_tendsto htend
            (Eventually.of_forall hseq))
          exact ⟨j, hj, hc_in⟩
        · exact hgt_mem t hct ht.2
      have hbc := ih (s.erase i).card (hcard ▸ Finset.card_erase_lt_of_mem hi) (s.erase i) rfl
        (fun j hj ↦ hcl j (Finset.mem_of_mem_erase hj))
        (fun j hj ↦ hh' j (Finset.mem_of_mem_erase hj)) c b hlt.le hcov_cb
      linarith [abs_sub_le (h b) (h c) (h a)]

/-- **Explicit global Lipschitz continuity of `setFnLovasz f`**: `setFnLovasz f` is Lipschitz with
constant `sup_{σ} ‖greedyVec f σ‖₂`. -/
theorem lipschitzWith_setFnLovasz_sup {n : ℕ} (f : Finset (Fin n) → ℝ) :
    LipschitzWith (Finset.univ.sup fun σ : Fin n ≃ Fin n ↦
      ‖WithLp.toLp 2 (greedyVec f σ)‖₊) (setFnLovasz f) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  let L : ℝ≥0 := Finset.univ.sup fun σ : Fin n ≃ Fin n ↦ ‖WithLp.toLp 2 (greedyVec f σ)‖₊
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • y
  let A : (Fin n ≃ Fin n) → Set ℝ := fun σ ↦
    γ ⁻¹' {w : EuclideanSpace ℝ (Fin n) | Antitone (fun i ↦ w (σ i))}
  have hh : ∀ σ ∈ (Finset.univ : Finset (Fin n ≃ Fin n)), ∀ u ∈ A σ, ∀ v ∈ A σ,
      |setFnLovasz f (γ u) - setFnLovasz f (γ v)| ≤ ((L : ℝ) * ‖x - y‖) * |u - v| := by
    intro σ _ u hu v hv
    let g := WithLp.toLp 2 (greedyVec f σ)
    rw [setFnLovasz_eq_add_inner_on_permCone f hu, setFnLovasz_eq_add_inner_on_permCone f hv,
      show f ∅ + ⟪g, γ u⟫_ℝ - (f ∅ + ⟪g, γ v⟫_ℝ) = ⟪g, (u - v) • (y - x)⟫_ℝ by
        rw [show (u - v) • (y - x) = γ u - γ v by dsimp [γ]; module, inner_sub_right]; ring]
    have hg : ‖g‖ ≤ (L : ℝ) := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun τ : Fin n ≃ Fin n ↦ ‖WithLp.toLp 2 (greedyVec f τ)‖₊)
        (Finset.mem_univ σ))
    calc |⟪g, (u - v) • (y - x)⟫_ℝ| ≤ ‖g‖ * ‖(u - v) • (y - x)‖ := abs_real_inner_le_norm _ _
      _ = ‖g‖ * (|u - v| * ‖x - y‖) := by rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      _ ≤ ((L : ℝ) * ‖x - y‖) * |u - v| :=
          (mul_le_mul_of_nonneg_right hg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans_eq
            (by ring)
  have hbound := abs_sub_le_of_cover_closed Finset.univ A
    (fun σ _ ↦ (isClosed_permCone σ).preimage (by dsimp only [γ]; fun_prop)) hh 0 1 zero_le_one
    fun t _ ↦ ⟨Tuple.sortDesc (WithLp.ofLp (γ t)), Finset.mem_univ _,
      Tuple.antitone_sortDesc (WithLp.ofLp (γ t))⟩
  simpa only [show γ 0 = x by simp [γ], show γ 1 = y by simp [γ], sub_zero, mul_one,
    ← Real.dist_eq, ← dist_eq_norm, dist_comm (setFnLovasz f y) (setFnLovasz f x)] using hbound

/-- Existential Lipschitz bound for `setFnLovasz f`. -/
theorem lipschitzWith_setFnLovasz {n : ℕ} (f : Finset (Fin n) → ℝ) :
    ∃ L0x : ℝ≥0, LipschitzWith L0x (setFnLovasz f) := ⟨_, lipschitzWith_setFnLovasz_sup f⟩

/-- Global continuity of `setFnLovasz f` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_setFnLovasz {n : ℕ} (f : Finset (Fin n) → ℝ) : Continuous (setFnLovasz f) :=
  (lipschitzWith_setFnLovasz_sup f).continuous

/-- **Second-variable Lipschitz inheritance**: if `IsLipschitzInSecond f L0y` and
`x ∈ unitHypercube n`, then `y ↦ lovaszKernel f x y` is `L0y`-Lipschitz. -/
theorem lipschitzWith_lovaszKernel_snd {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0}
    (hf : IsLipschitzInSecond f L0y) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n) :
    LipschitzWith L0y (fun y ↦ lovaszKernel f x y) := by
  obtain ⟨k, w, A, _, hw0, hw1, _, hval⟩ := exists_chain_convexComb_unitHypercube hx
  rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
  rw [lovaszKernel_def, lovaszKernel_def, hval (fun S ↦ f S y₁), hval (fun S ↦ f S y₂),
    Real.dist_eq, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ ↦ (mul_sub (w i) (f (A i) y₁) (f (A i) y₂)).symm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hw1, one_mul]))
  rw [abs_mul, abs_of_nonneg (hw0 i)]
  exact mul_le_mul_of_nonneg_left
    (by rw [← Real.dist_eq]; exact (isLipschitzInSecond_iff.mp hf (A i)).dist_le_mul y₁ y₂) (hw0 i)

/-- **Joint continuity of `lovaszKernel f`**: if `y ↦ f S y` is continuous for every `S`, then
`(x, y) ↦ lovaszKernel f x y` is continuous everywhere. -/
theorem continuous_lovaszKernel {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) :
    Continuous (Function.uncurry (lovaszKernel f)) := by
  let D : (Fin n ≃ Fin n) → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun σ ↦ {x : EuclideanSpace ℝ (Fin n) | Antitone (fun i ↦ x (σ i))} ×ˢ Set.univ
  let g : (Fin n ≃ Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun σ p ↦ f ∅ p.2 + ∑ i : Fin n, p.1 i * greedyVec (fun S ↦ f S p.2) σ i
  have hg_cont : ∀ σ : Fin n ≃ Fin n, Continuous (g σ) := fun σ ↦ by
    have hgre : ∀ i : Fin n, Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ greedyVec (fun S ↦ f S p.2) σ i) := fun i ↦ by
      simp_rw [greedyVec_apply, marginalReturn_def]
      exact ((hcont _).comp continuous_snd).sub ((hcont _).comp continuous_snd)
    dsimp only [g]; fun_prop
  have heq_on : ∀ σ p, p ∈ D σ → Function.uncurry (lovaszKernel f) p = g σ p := fun σ p hp ↦ by
    change lovaszKernel f p.1 p.2 = g σ p; rw [lovaszKernel_def]
    exact setFnLovasz_eq_on_permCone (fun S ↦ f S p.2) hp.1
  rw [continuous_iff_isClosed]; intro F hF
  have hpre : Function.uncurry (lovaszKernel f) ⁻¹' F =
      ⋃ σ : Fin n ≃ Fin n, D σ ∩ (g σ) ⁻¹' F := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hpF ↦ ?_, fun ⟨σ, hpD, hpg⟩ ↦ by simpa [heq_on σ p hpD] using hpg⟩
    let σ := Tuple.sortDesc (WithLp.ofLp p.1)
    have hpD : p ∈ D σ := ⟨Tuple.antitone_sortDesc (WithLp.ofLp p.1), Set.mem_univ _⟩
    exact ⟨σ, hpD, by simpa [heq_on σ p hpD] using hpF⟩
  rw [hpre]
  exact isClosed_iUnion_of_finite fun σ ↦
    ((isClosed_permCone σ).prod isClosed_univ).inter (hF.preimage (hg_cont σ))

/-- Joint `ContinuousOn` for `lovaszKernel f` on `unitHypercube n ×ˢ Y`. -/
theorem continuousOn_lovaszKernel {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y))
    (Y : Set (EuclideanSpace ℝ (Fin m))) :
    ContinuousOn (Function.uncurry (lovaszKernel f)) (unitHypercube n ×ˢ Y) :=
  (continuous_lovaszKernel hcont).continuousOn

end LovaszKernelProperties

/-! ### Maximal chains, greedy subgradients, measurability & norm bounds -/

section SubgradientsAndBounds

/-- **Definition `def:subg` (general maximal chain)**: for submodular `f`, any nonincreasing `σ`
for `x` yields a subgradient in `Optimization.hilbertSubdiff (setFnLovasz f) x`. -/
theorem greedyVec_mem_hilbertSubdiff_of_antitone {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : TauCeti.IsSubmodular f) {x : EuclideanSpace ℝ (Fin n)} {σ : Fin n ≃ Fin n}
    (hxσ : Antitone (fun i ↦ x (σ i))) :
    WithLp.toLp 2 (greedyVec f σ) ∈ Optimization.hilbertSubdiff (setFnLovasz f) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro x'
  let f₀ : Finset (Fin n) → ℝ := fun S ↦ f S - f ∅
  have hf₀_sub : TauCeti.IsSubmodular f₀ := by
    rw [TauCeti.isSubmodular_def]; intro S T; dsimp only [f₀]; linarith [hf.apply S T]
  have hle_ext := sum_mul_le_lovaszExtension_of_mem_basePolyhedron (sub_self (f ∅)) (WithLp.ofLp x')
    (edmonds_greedy_basePolyhedron (sub_self (f ∅)) hf₀_sub (w := WithLp.ofLp x) hxσ).1
  have hinner : ⟪WithLp.toLp 2 (greedyVec f σ), x' - x⟫_ℝ =
      (∑ i : Fin n, x' i * greedyVec f₀ σ i) - ∑ i : Fin n, x i * greedyVec f₀ σ i := by
    rw [PiLp.inner_apply, ← greedyVec_sub_const f (f ∅) σ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PiLp.sub_apply, Real.inner_apply]
      change greedyVec f₀ σ i * (x' i - x i) = x' i * greedyVec f₀ σ i - x i * greedyVec f₀ σ i
      ring
  rw [setFnLovasz_eq_sub_const f x, setFnLovasz_eq_sub_const f x',
    lovaszExtension_eq_sum_greedyVec f₀ (w := WithLp.ofLp x) hxσ, hinner]
  change f ∅ + (∑ i : Fin n, x i * greedyVec f₀ σ i) + ((∑ i : Fin n, x' i * greedyVec f₀ σ i) -
    ∑ i : Fin n, x i * greedyVec f₀ σ i) ≤ f ∅ + lovaszExtension f₀ (WithLp.ofLp x')
  linarith

/-- **Subgradient membership**: `canonicalGreedySubgrad f x` lies in
`Optimization.hilbertSubdiff (setFnLovasz f) x` for submodular `f`. -/
theorem canonicalGreedySubgrad_mem_hilbertSubdiff {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : TauCeti.IsSubmodular f) (x : EuclideanSpace ℝ (Fin n)) :
    canonicalGreedySubgrad f x ∈ Optimization.hilbertSubdiff (setFnLovasz f) x := by
  rw [canonicalGreedySubgrad_def]
  exact greedyVec_mem_hilbertSubdiff_of_antitone hf (Tuple.antitone_sortDesc (WithLp.ofLp x))

/-- Marginal-difference formula for `canonicalGreedySubgrad f x` along the
maximal chain `chainPrefix (Tuple.sortDesc (WithLp.ofLp x))`. -/
theorem canonicalGreedySubgrad_apply_perm {n : ℕ} (f : Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    canonicalGreedySubgrad f x (Tuple.sortDesc (WithLp.ofLp x) i) =
      f (chainPrefix (Tuple.sortDesc (WithLp.ofLp x)) i.succ) -
        f (chainPrefix (Tuple.sortDesc (WithLp.ofLp x)) i.castSucc) := by
  rw [canonicalGreedySubgrad_apply]; exact greedyVec_sigma f (Tuple.sortDesc (WithLp.ofLp x)) i

/-- Each sorting cell `{x | Tuple.sortDesc (WithLp.ofLp x) = σ}` is Borel measurable. -/
theorem measurableSet_sortDesc_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | Tuple.sortDesc (WithLp.ofLp x) = σ} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | Tuple.sortDesc (WithLp.ofLp x) = σ} =
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x | x (σ j) ≤ x (σ i)}) ∩
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j) (_ : ¬ (σ i ≤ σ j)), {x | x (σ i) ≠ x (σ j)}) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, eq_comm (b := σ),
      Tuple.eq_sortDesc_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 hij, fun i j hij hn h ↦ hn (h2 hij h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j hij, fun i j hij h ↦
        not_not.mp fun hn ↦ h2 i j hij hn h⟩⟩]
  refine MeasurableSet.inter ?_ ?_
  · exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_le
      (PiLp.continuous_apply 2 _ (σ j)).measurable (PiLp.continuous_apply 2 _ (σ i)).measurable
  · exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ .iInter fun _ ↦
      (measurableSet_eq_fun (PiLp.continuous_apply 2 _ (σ i)).measurable
        (PiLp.continuous_apply 2 _ (σ j)).measurable).compl

/-- Joint Borel measurability of `(x, y) ↦ canonicalGreedySubgrad (fun S ↦ f S y) x` whenever
`y ↦ f S y` is measurable for every `S`. -/
theorem measurable_canonicalGreedySubgrad_uncurry_of_measurable {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ S : Finset (Fin n), Measurable (fun y ↦ f S y)) :
    Measurable (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst) := by
  refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  let piece : Equiv.Perm (Fin n) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ := fun σ z ↦
    Set.indicator ((fun w : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) ↦ w.fst) ⁻¹' {x | Tuple.sortDesc (WithLp.ofLp x) = σ})
      (fun w ↦ greedyVec (fun S ↦ f S w.snd) σ i) z
  rw [show (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      WithLp.ofLp (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst) i) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin n), piece σ z by
    funext z; rw [show WithLp.ofLp (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst) i =
        greedyVec (fun S ↦ f S z.snd) (Tuple.sortDesc (WithLp.ofLp z.fst)) i from
      canonicalGreedySubgrad_apply _ _ _,
      Finset.sum_eq_single (Tuple.sortDesc (WithLp.ofLp z.fst))]
    · simp [piece]
    · intro σ _ hne; simp [piece, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.indicator ?_ ?_
  · simp_rw [greedyVec_apply, marginalReturn_def]
    have hsnd := (continuous_snd.comp (WithLp.prod_continuous_ofLp 2
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))).measurable
    exact ((hmeas _).comp hsnd).sub ((hmeas _).comp hsnd)
  · exact (measurableSet_sortDesc_eq σ).preimage
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable

/-- Joint Borel measurability of `(x, y) ↦ canonicalGreedySubgrad (fun S ↦ f S y) x` when each
`f S` is continuous. -/
theorem measurable_canonicalGreedySubgrad_uncurry {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) :
    Measurable (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst) :=
  measurable_canonicalGreedySubgrad_uncurry_of_measurable fun S ↦ (hcont S).measurable

/-- Borel measurability of `canonicalGreedySubgrad f`. -/
theorem measurable_canonicalGreedySubgrad {n : ℕ} (f : Finset (Fin n) → ℝ) :
    Measurable (canonicalGreedySubgrad f) := by
  let F : Finset (Fin n) → EuclideanSpace ℝ (Fin 0) → ℝ := fun S _ ↦ f S
  rw [show canonicalGreedySubgrad f = (fun z ↦ canonicalGreedySubgrad (fun S ↦ F S z.snd) z.fst) ∘
      fun x ↦ WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin 0))) from funext fun x ↦ by
    rw [Function.comp_apply, canonicalGreedySubgrad_def, canonicalGreedySubgrad_def]; rfl]
  exact (measurable_canonicalGreedySubgrad_uncurry_of_measurable (f := F)
      fun _ ↦ measurable_const).comp
    ((WithLp.measurable_toLp 2 _).comp (measurable_id.prodMk measurable_const))

/-- **Lemma `lem:gxb` (value-bound part)**: if `|setFnLovasz f x| ≤ M` on `unitHypercube n`,
then every `g ∈ Optimization.hilbertSubdiff (setFnLovasz f) x` satisfies `‖g‖ ≤ 4 * M`. -/
theorem norm_subgrad_le_four_mul {n : ℕ} {f : Finset (Fin n) → ℝ} {M : ℝ}
    (hM : ∀ x ∈ unitHypercube n, |setFnLovasz f x| ≤ M) (x : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ Optimization.hilbertSubdiff (setFnLovasz f) x) :
    ‖g‖ ≤ 4 * M := by
  let f₀ : Finset (Fin n) → ℝ := fun S ↦ f S - f ∅
  have hsub_y : ∀ y : EuclideanSpace ℝ (Fin n),
      lovaszExtension f₀ (WithLp.ofLp x) + ⟪g, y - x⟫_ℝ ≤ lovaszExtension f₀ (WithLp.ofLp y) :=
    fun y ↦ by have hxy := Optimization.mem_hilbertSubdiff_iff.mp hg y
               rw [setFnLovasz_eq_sub_const f x, setFnLovasz_eq_sub_const f y] at hxy; linarith
  have hinner_x : ⟪g, x⟫_ℝ = lovaszExtension f₀ (WithLp.ofLp x) := by
    have h0 := hsub_y 0; have h2 := hsub_y ((2 : ℝ) • x)
    rw [show (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n))) = 0 from rfl, lovaszExtension_zero,
      zero_sub, inner_neg_right] at h0
    rw [show WithLp.ofLp ((2 : ℝ) • x) = (2 : ℝ) • WithLp.ofLp x from rfl,
      lovaszExtension_smul_nonneg f₀ (by norm_num) (WithLp.ofLp x), two_smul,
      add_sub_cancel_right] at h2; linarith
  have hsup_y : ∀ y : EuclideanSpace ℝ (Fin n), ⟪g, y⟫_ℝ ≤ lovaszExtension f₀ (WithLp.ofLp y) :=
    fun y ↦ by have hy := hsub_y y; rw [inner_sub_right, hinner_x] at hy; linarith
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 ≤ g i
  have hbd : ∀ S : Finset (Fin n), |f S| ≤ M := fun S ↦ by
    simpa only [setFnLovasz_indicator] using hM (indicatorLp S) (indicatorLp_mem_unitHypercube S)
  have hpos_sum : ∑ i ∈ P, |g i| ≤ 2 * M := by
    have hsum_eq : ∑ i ∈ P, |g i| = ⟪g, indicatorLp P⟫_ℝ := by
      rw [PiLp.inner_apply, ← Finset.sum_subset P.subset_univ]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          simp [indicatorLp_apply, hi, abs_of_nonneg (Finset.mem_filter.mp hi).2]
      · intro i _ hi; simp [indicatorLp_apply, hi]
    have hlov_ind : lovaszExtension f₀ (WithLp.ofLp (indicatorLp P)) = f P - f ∅ := by
      rw [indicatorLp_def]; exact (lovaszExtension_indicator f₀ P).trans (by dsimp [f₀]; ring)
    linarith [hsup_y (indicatorLp P), (le_abs_self (f P)).trans (hbd P),
      (neg_le_abs (f ∅)).trans (hbd ∅)]
  have hneg_sum : ∑ i ∈ Pᶜ, |g i| ≤ 2 * M := by
    let yneg : EuclideanSpace ℝ (Fin n) := indicatorLp P - indicatorLp Finset.univ
    have hsum_eq : ∑ i ∈ Pᶜ, |g i| = ⟪g, yneg⟫_ℝ := by
      rw [PiLp.inner_apply, ← Finset.sum_subset Pᶜ.subset_univ]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          have hnot : i ∉ P := Finset.mem_compl.mp hi
          have hgi : g i < 0 := lt_of_not_ge fun h ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [yneg, indicatorLp_apply, hnot, abs_of_neg hgi]
      · intro i _ hi; have hin : i ∈ P := by simpa using hi
        simp [yneg, indicatorLp_apply, hin]
    have hlov_neg : lovaszExtension f₀ (WithLp.ofLp yneg) = f P - f Finset.univ := by
      rw [show WithLp.ofLp yneg = fun i : Fin n ↦ (fun e ↦ if e ∈ P then (1 : ℝ) else 0) i + (-1)
        from funext fun i ↦ by simp [yneg, indicatorLp_apply, sub_eq_add_neg],
        lovaszExtension_add_const, lovaszExtension_indicator]; dsimp [f₀]; ring
    linarith [hsup_y yneg, (le_abs_self (f P)).trans (hbd P),
      (neg_le_abs (f Finset.univ)).trans (hbd Finset.univ)]
  have hL2_le_L1 : ‖g‖ ≤ ∑ i : Fin n, |g i| := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [fun i : Fin n ↦ (sq_abs (g i)).symm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  rw [← Finset.sum_add_sum_compl P (fun i ↦ |g i|)] at hL2_le_L1; linarith

/-- **Kuhn-simplex interior argument**: if `LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n)`,
then every greedy vector `WithLp.toLp 2 (greedyVec f σ)` has norm `≤ L0x`. -/
theorem norm_greedyVec_le_of_lipschitzOnWith {n : ℕ} {f : Finset (Fin n) → ℝ} {L0x : ℝ≥0}
    (hlip : LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n)) (σ : Fin n ≃ Fin n) :
    ‖WithLp.toLp 2 (greedyVec f σ)‖ ≤ L0x := by
  let g : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (greedyVec f σ)
  by_cases hg0 : g = 0
  · change ‖g‖ ≤ (L0x : ℝ); rw [hg0, norm_zero]; exact L0x.coe_nonneg
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact hg0 (Subsingleton.elim g 0)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let w0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun e : Fin n ↦
      (2 * ((n : ℝ) - ((σ.symm e).val : ℝ)) - 1) / (2 * (n : ℝ))
    let ε : ℝ := 1 / (4 * (n : ℝ) * ‖g‖); have hε : 0 < ε := by positivity
    let w1 : EuclideanSpace ℝ (Fin n) := w0 + ε • g
    have hw0_bounds : ∀ e : Fin n, 1 / (2 * (n : ℝ)) ≤ w0 e ∧ w0 e ≤ 1 - 1 / (2 * (n : ℝ)) := by
      intro e
      have hk_le : ((σ.symm e).val : ℝ) + 1 ≤ n := by exact_mod_cast (σ.symm e).isLt
      have hk_nn : (0 : ℝ) ≤ ((σ.symm e).val : ℝ) := Nat.cast_nonneg _
      refine ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), ?_⟩
      change (2 * ((n : ℝ) - ((σ.symm e).val : ℝ)) - 1) / (2 * (n : ℝ)) ≤ 1 - 1 / (2 * (n : ℝ))
      rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; linarith
    have hw0_mem : w0 ∈ unitHypercube n := mem_unitHypercube_iff.mpr fun e ↦
      ⟨(by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ))).trans (hw0_bounds e).1,
       (hw0_bounds e).2.trans (by linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) by positivity])⟩
    have hεg_coord : ∀ e : Fin n, |ε * g e| ≤ 1 / (4 * (n : ℝ)) := fun e ↦ by
      have hg_c : |g e| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le g e
      rw [abs_mul, abs_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left hg_c hε.le).trans_eq
        (by dsimp [ε]; field_simp [hnR.ne', hg_pos.ne'])
    have hw1_mem : w1 ∈ unitHypercube n := mem_unitHypercube_iff.mpr fun e ↦ by
      have hb := hw0_bounds e; have hc := abs_le.mp (hεg_coord e)
      have h24 : (1 : ℝ) / (4 * n) ≤ 1 / (2 * n) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      change w0 e + ε * g e ∈ Icc 0 1; constructor <;> linarith
    have hw0_app : ∀ i : Fin n, w0 (σ i) = (2 * ((n : ℝ) - i.val) - 1) / (2 * n) :=
      fun i ↦ by simp [w0]
    have hw0_anti : Antitone (fun i ↦ w0 (σ i)) := fun i j hij ↦ by
      dsimp only; rw [hw0_app i, hw0_app j]
      have hijR : (i.val : ℝ) ≤ j.val := by exact_mod_cast Fin.le_iff_val_le_val.mp hij
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hw1_anti : Antitone (fun i ↦ w1 (σ i)) := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hijR : (i.val : ℝ) + 1 ≤ j.val := by
          exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
        have hgap : 1 / (n : ℝ) ≤ w0 (σ i) - w0 (σ j) := by
          rw [hw0_app i, hw0_app j, ← sub_div, le_div_iff₀ (by positivity)]
          have : 1 / (n : ℝ) * (2 * (n : ℝ)) = 2 := by field_simp [hnR.ne']
          linarith
        have hci := abs_le.mp (hεg_coord (σ i)); have hcj := abs_le.mp (hεg_coord (σ j))
        have h14 : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) < 1 / (n : ℝ) := by
          rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        change w0 (σ j) + ε * g (σ j) ≤ w0 (σ i) + ε * g (σ i); linarith
    have hdiff : setFnLovasz f w1 - setFnLovasz f w0 = ε * ‖g‖ ^ 2 := by
      rw [setFnLovasz_eq_add_inner_on_permCone f hw1_anti,
        setFnLovasz_eq_add_inner_on_permCone f hw0_anti,
        show f ∅ + ⟪g, w1⟫_ℝ - (f ∅ + ⟪g, w0⟫_ℝ) = ⟪g, w1 - w0⟫_ℝ by rw [inner_sub_right]; ring,
        show w1 - w0 = ε • g by simp [w1], real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hdist := hlip.dist_le_mul w1 hw1_mem w0 hw0_mem
    rw [Real.dist_eq, hdiff, abs_of_nonneg (by positivity), dist_eq_norm,
      show w1 - w0 = ε • g by simp [w1], norm_smul, Real.norm_of_nonneg hε.le] at hdist
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hε hg_pos)

/-- A `unitHypercube n` Lipschitz bound upgrades to a global Lipschitz bound. -/
theorem lipschitzWith_of_lipschitzOnWith_unitHypercube {n : ℕ} {f : Finset (Fin n) → ℝ}
    {L0x : ℝ≥0} (hlip : LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n)) :
    LipschitzWith L0x (setFnLovasz f) :=
  (lipschitzWith_setFnLovasz_sup f).weaken (Finset.sup_le fun σ _ ↦
    NNReal.coe_le_coe.mp (norm_greedyVec_le_of_lipschitzOnWith hlip σ))

/-- **Lemma `lem:gxb` (`unitHypercube n` Lipschitz part)**: `‖canonicalGreedySubgrad f x‖ ≤ L0x`
when `LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n)`. -/
theorem norm_canonicalGreedySubgrad_le_lipschitzOn {n : ℕ} {f : Finset (Fin n) → ℝ} {L0x : ℝ≥0}
    (hlip : LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n))
    (x : EuclideanSpace ℝ (Fin n)) : ‖canonicalGreedySubgrad f x‖ ≤ L0x := by
  rw [canonicalGreedySubgrad_def]
  exact norm_greedyVec_le_of_lipschitzOnWith hlip (Tuple.sortDesc (WithLp.ofLp x))

/-- Global Lipschitz bound for subgradients via `hasBoundedSubgradOn_univ_of_lipschitzWith`. -/
theorem norm_subgrad_le_lipschitzWith {n : ℕ} {f : Finset (Fin n) → ℝ} {L0x : ℝ≥0}
    (hlip : LipschitzWith L0x (setFnLovasz f)) (x : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ Optimization.hilbertSubdiff (setFnLovasz f) x) :
    ‖g‖ ≤ L0x :=
  Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith hlip x (Set.mem_univ x) g hg

/-- Local `LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n)` bounds every global subgradient
`g ∈ Optimization.hilbertSubdiff (setFnLovasz f) x` by `L0x`. -/
theorem norm_subgrad_le_lipschitzOn {n : ℕ} {f : Finset (Fin n) → ℝ} {L0x : ℝ≥0}
    (hlip : LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n))
    (x : EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ Optimization.hilbertSubdiff (setFnLovasz f) x) : ‖g‖ ≤ L0x :=
  norm_subgrad_le_lipschitzWith (lipschitzWith_of_lipschitzOnWith_unitHypercube hlip) x hg

/-- **Combined subgradient norm bound (`\label{lem:gxb}` & `L_0 = min {L_{0x}, 4M}`)**: for
submodular `f` that is `L0x`-Lipschitz and `M`-bounded on `unitHypercube n`,
`‖canonicalGreedySubgrad f x‖ ≤ min L0x (4 * M)` for all `x`. -/
theorem norm_canonicalGreedySubgrad_le_min {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : TauCeti.IsSubmodular f) {L0x : ℝ≥0} {M : ℝ}
    (hlip : LipschitzOnWith L0x (setFnLovasz f) (unitHypercube n))
    (hM : ∀ x ∈ unitHypercube n, |setFnLovasz f x| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖canonicalGreedySubgrad f x‖ ≤ min (L0x : ℝ) (4 * M) :=
  le_min (norm_canonicalGreedySubgrad_le_lipschitzOn hlip x)
    (norm_subgrad_le_four_mul hM x (canonicalGreedySubgrad_mem_hilbertSubdiff hf x))

end SubgradientsAndBounds

end Papers.arxiv_2601_21243
