module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Aleotti, Davide Bianchi, Florian
   Bossmann, Marco Donatelli, Pietro Maurino, "Iterated graph Laplacian for image restoration
   problems", arXiv:2607.17313, https://arxiv.org/abs/2607.17313. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Discrete Normalized Norms and Spatial Pixel Graphs (`arXiv:2607.17313v1`, Section 2)

Normalized discrete $\ell^q$ and $\ell^\infty$ norms, normalized Euclidean inner product,
set-valued normalized $\ell^q$ distance, grayscale $[0, 1]$ box bounds, Manhattan and toroidal
pixel graphs, and the dimension-free spatial degree bound $d_R \le 2 R (R + 1)$.

## Main declarations

- **Norms, inner product & distance**: `Papers.arxiv_2607_17313.normQ`,
  `Papers.arxiv_2607_17313.normQ_add_le`, `Papers.arxiv_2607_17313.normQ_le_normQ`,
  `Papers.arxiv_2607_17313.normQ_le_normInfty`,
  `Papers.arxiv_2607_17313.normInfty_le_card_rpow_mul_normQ`,
  `Papers.arxiv_2607_17313.normInfty`, `Papers.arxiv_2607_17313.normInfty_eq_norm`,
  `Papers.arxiv_2607_17313.normInner`, `Papers.arxiv_2607_17313.abs_normInner_le`,
  `Papers.arxiv_2607_17313.distQ`, `Papers.arxiv_2607_17313.normQ_le_one_of_mem_Icc`.
- **Spatial pixel graphs**: `Papers.arxiv_2607_17313.manhattanDist`,
  `Papers.arxiv_2607_17313.manhattanSpatialGraph`,
  `Papers.arxiv_2607_17313.card_neighborFinset_manhattanSpatialGraph_le`,
  `Papers.arxiv_2607_17313.torusManhattanDist`,
  `Papers.arxiv_2607_17313.torusManhattanGraph`,
  `Papers.arxiv_2607_17313.card_neighborFinset_torusManhattanGraph_le`,
  `Papers.arxiv_2607_17313.zmodSignedRep`.

## Source correspondence

Corresponds to `iterated_graph_Laplacian.tex` Section 2
(`\label{sec:graph_theory}`: discrete image model, normalized norms $\|\cdot\|_q$ and
$\|\cdot\|_\infty$, normalized inner product, Manhattan distance $\mathrm{dist}(i, j)$,
neighborhood $\mathcal{N}_R(i)$, and uniform spatial degree bound
`\label{eq:spatial-degree_uniform_norm}`), together with the normalized $\ell^2$ set distance
$\mathrm{dist}_2(\cdot, U)$ from Section 5.2 and the $[0, 1]$ grayscale box bound from
Sections 1–2 and Remark 6.5.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2607_17313

/-! ### 1. Discrete Normalized Norms, Inner Product, and Set Distance -/

section DiscreteNorms

variable {P : Type*} [Fintype P]

/-- Normalized discrete $\ell^q$ norm
$\|x\|_q = \bigl(\frac{1}{|P|} \sum_{i \in P} |x(i)|^q\bigr)^{1/q}$. -/
noncomputable def normQ (q : ℝ) (x : P → ℝ) : ℝ :=
  ((∑ i : P, |x i| ^ q) / Fintype.card P) ^ (1 / q)

/-- Definitional expansion of `normQ`. -/
lemma normQ_def (q : ℝ) (x : P → ℝ) :
    normQ q x = ((∑ i : P, |x i| ^ q) / Fintype.card P) ^ (1 / q) := rfl

@[simp, grind =]
lemma normQ_apply (q : ℝ) (x : P → ℝ) :
    normQ q x = ((∑ i : P, |x i| ^ q) / Fintype.card P) ^ (1 / q) := rfl

@[simp 1100]
lemma normQ_zero {q : ℝ} (hq : 0 < q) : normQ q (0 : P → ℝ) = 0 := by
  rw [normQ_apply]; simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

/-- Nonnegativity of `normQ`. -/
lemma normQ_nonneg (q : ℝ) (x : P → ℝ) : 0 ≤ normQ q x :=
  Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Nat.cast_nonneg _)) _

/-- Raising `normQ` to the $q$-th power for $0 < q$. -/
lemma normQ_rpow_q {q : ℝ} (hq : 0 < q) (x : P → ℝ) :
    (normQ q x) ^ q = (∑ i : P, |x i| ^ q) / Fintype.card P := by
  rw [normQ_apply, ← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)), one_div_mul_cancel hq.ne',
    Real.rpow_one]

/-- Positive homogeneity of `normQ` for $0 < q$. -/
lemma normQ_smul {q : ℝ} (hq : 0 < q) (c : ℝ) (x : P → ℝ) :
    normQ q (c • x) = |c| * normQ q x := by
  rw [normQ_apply, normQ_apply]
  have hsum : (∑ i : P, |(c • x) i| ^ q) = |c| ^ q * ∑ i : P, |x i| ^ q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
  rw [hsum, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) q)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Nat.cast_nonneg _)), ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq.ne',
    Real.rpow_one]

/-- Negation invariance of `normQ`. -/
lemma normQ_neg (q : ℝ) (x : P → ℝ) : normQ q (-x) = normQ q x := by
  simp only [normQ_apply, Pi.neg_apply, abs_neg]

/-- Symmetry of `normQ q (x - y)`. -/
lemma normQ_sub_comm (q : ℝ) (x y : P → ℝ) : normQ q (x - y) = normQ q (y - x) := by
  rw [← normQ_neg, neg_sub]

/-- Minkowski's triangle inequality for `normQ` with $1 \le q$. -/
theorem normQ_add_le {q : ℝ} (hq : 1 ≤ q) (x y : P → ℝ) :
    normQ q (x + y) ≤ normQ q x + normQ q y := by
  have hcard : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
  have hdiv (z : P → ℝ) : normQ q z = (∑ i : P, |z i| ^ q) ^ (1 / q) /
      (Fintype.card P : ℝ) ^ (1 / q) := by
    rw [normQ_apply, Real.div_rpow (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hcard]
  rw [hdiv (x + y), hdiv x, hdiv y, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hcard _)
  simpa only [Pi.add_apply] using Real.Lp_add_le (Finset.univ : Finset P) x y hq

/-- Triangle inequality for differences in `normQ` with $1 \le q$. -/
lemma normQ_sub_le_normQ_sub_add_normQ_sub {q : ℝ} (hq : 1 ≤ q) (x y z : P → ℝ) :
    normQ q (x - z) ≤ normQ q (x - y) + normQ q (y - z) := by
  simpa only [sub_add_sub_cancel] using normQ_add_le hq (x - y) (y - z)

/-- Reverse triangle inequality for `normQ` with $1 \le q$. -/
lemma abs_normQ_sub_normQ_le {q : ℝ} (hq : 1 ≤ q) (a b : P → ℝ) :
    |normQ q a - normQ q b| ≤ normQ q (a - b) := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have h := normQ_add_le hq (a - b) b; rw [sub_add_cancel] at h; linarith
  · have h := normQ_add_le hq (b - a) a; rw [sub_add_cancel, normQ_sub_comm] at h; linarith

/-- Evaluation of `normQ` at $q = 1$. -/
lemma normQ_one_eq (x : P → ℝ) : normQ 1 x = (∑ i : P, |x i|) / Fintype.card P := by
  simp [normQ_apply]

/-- Evaluation of `(normQ 2 x) ^ 2`. -/
lemma normQ_two_sq_eq (x : P → ℝ) : (normQ 2 x) ^ 2 = (∑ i : P, (x i) ^ 2) / Fintype.card P := by
  simpa [Real.rpow_two, sq_abs] using normQ_rpow_q (P := P) (by norm_num : (0 : ℝ) < 2) x

/-- Continuity of `normQ q` on $P \to \mathbb{R}$ for $0 < q$. -/
lemma continuous_normQ {q : ℝ} (hq : 0 < q) : Continuous (normQ q : (P → ℝ) → ℝ) := by
  rw [show (normQ q : (P → ℝ) → ℝ) =
      fun x ↦ ((∑ i : P, |x i| ^ q) / (Fintype.card P : ℝ)) ^ (1 / q) from funext (normQ_apply q)]
  exact ((continuous_finsetSum Finset.univ fun i _ ↦ (continuous_abs.comp
    (continuous_apply i)).rpow_const fun _ ↦ Or.inr hq.le).div_const _).rpow_const
    fun _ ↦ Or.inr (by positivity)

section NonemptyDiscreteNorms

variable [Nonempty P]

/-- Definiteness of `normQ` for $0 < q$. -/
lemma normQ_eq_zero_iff {q : ℝ} (hq : 0 < q) {x : P → ℝ} : normQ q x = 0 ↔ x = 0 := by
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ (∑ i : P, |x i| ^ q) / Fintype.card P :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hcard.le
  rw [normQ_apply, Real.rpow_eq_zero hnn (one_div_ne_zero hq.ne'), div_eq_zero_iff,
    or_iff_left hcard.ne', Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Real.rpow_nonneg (abs_nonneg _) _]
  simp only [Finset.mem_univ, forall_true_left, Real.rpow_eq_zero (abs_nonneg _) hq.ne',
    abs_eq_zero, funext_iff, Pi.zero_apply]

/-- Strict positivity of `normQ` on nonzero vectors for $0 < q$. -/
lemma normQ_pos_iff {q : ℝ} (hq : 0 < q) {x : P → ℝ} : 0 < normQ q x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (normQ_nonneg q x), ne_comm, not_iff_not,
    normQ_eq_zero_iff hq]

/-- Monotonicity $\|x\|_p \le \|x\|_q$ for $0 < p \le q$. -/
theorem normQ_le_normQ {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (x : P → ℝ) :
    normQ p x ≤ normQ q x := by
  have hq : 0 < q := hp.trans_le hpq
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  let w : P → ℝ := fun _ ↦ 1 / Fintype.card P
  have hw_nn : ∀ i ∈ (Finset.univ : Finset P), 0 ≤ w i := fun _ _ ↦ by positivity
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset P) w
    (fun i ↦ |x i| ^ p) hw_nn (by simp [w, hcard.ne'])
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ((one_le_div hp).mpr hpq)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw_nn i (Finset.mem_univ i)) (Real.rpow_nonneg (abs_nonneg _) _)) _) hmean
    (by positivity : 0 ≤ 1 / q)
  have hlhs : ((∑ i : P, w i * |x i| ^ p) ^ (q / p)) ^ (1 / q) = normQ p x := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i (Finset.mem_univ i))
      (Real.rpow_nonneg (abs_nonneg _) _)), show q / p * (1 / q) = 1 / p by
        field_simp [hp.ne', hq.ne'], normQ_apply]
    congr 1; simp only [w, one_div_mul_eq_div, ← Finset.sum_div]
  have hrhs : (∑ i : P, w i * (|x i| ^ p) ^ (q / p)) ^ (1 / q) = normQ q x := by
    rw [normQ_apply]; congr 1; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne']; simp only [w, one_div_mul_eq_div]
  rwa [hlhs, hrhs] at hpow

/-- Discrete $\ell^\infty$ norm $\|x\|_\infty = \max_{i \in P} |x(i)|$. -/
def normInfty (x : P → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|

/-- Definitional expansion of `normInfty`. -/
lemma normInfty_def (x : P → ℝ) :
    normInfty x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| := rfl

@[simp, grind =]
lemma normInfty_apply (x : P → ℝ) :
    normInfty x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| := rfl

@[simp 1100]
lemma normInfty_zero : normInfty (0 : P → ℝ) = 0 := by simp [normInfty_apply]

/-- Nonnegativity of `normInfty`. -/
lemma normInfty_nonneg (x : P → ℝ) : 0 ≤ normInfty x := by
  obtain ⟨i₀⟩ := ‹Nonempty P›
  exact (abs_nonneg (x i₀)).trans (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ i₀))

/-- Pointwise bound $|x(i)| \le \|x\|_\infty$. -/
lemma abs_apply_le_normInfty (x : P → ℝ) (i : P) : |x i| ≤ normInfty x :=
  Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)

/-- Characterization of $\|x\|_\infty \le c$. -/
lemma normInfty_le_iff (x : P → ℝ) {c : ℝ} : normInfty x ≤ c ↔ ∀ i : P, |x i| ≤ c := by
  simp [normInfty_apply]

/-- Domination $\|x\|_q \le \|x\|_\infty$ for $0 < q$. -/
theorem normQ_le_normInfty {q : ℝ} (hq : 0 < q) (x : P → ℝ) : normQ q x ≤ normInfty x := by
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  rw [normQ_apply]
  have hdiv : (∑ i : P, |x i| ^ q) / Fintype.card P ≤ (normInfty x) ^ q :=
    (div_le_iff₀ hcard).mpr ((Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
      (abs_apply_le_normInfty x i) hq.le).trans_eq (by simp [mul_comm]))
  calc ((∑ i : P, |x i| ^ q) / Fintype.card P) ^ (1 / q)
      ≤ ((normInfty x) ^ q) ^ (1 / q) := Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) hcard.le) hdiv (by positivity)
    _ = normInfty x := by
        rw [← Real.rpow_mul (normInfty_nonneg x), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Inverse-dimension bound $\|x\|_\infty \le |P|^{1/q} \|x\|_q$ for $0 < q$. -/
theorem normInfty_le_card_rpow_mul_normQ {q : ℝ} (hq : 0 < q) (x : P → ℝ) :
    normInfty x ≤ (Fintype.card P : ℝ) ^ (1 / q) * normQ q x := by
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  rw [normInfty_le_iff]; intro i
  have hle : |x i| ^ q ≤ (Fintype.card P : ℝ) * ((∑ j : P, |x j| ^ q) / Fintype.card P) := by
    rw [mul_div_cancel₀ _ hcard.ne']
    exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle
    (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one,
    Real.mul_rpow hcard.le (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hcard.le), ← normQ_apply] at hrpow

/-- Coincidence of `normInfty` with the Mathlib product norm. -/
lemma normInfty_eq_norm (x : P → ℝ) : normInfty x = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · rw [normInfty_le_iff]; exact fun i ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  · rw [pi_norm_le_iff_of_nonneg (normInfty_nonneg x)]
    exact fun i ↦ by simpa only [Real.norm_eq_abs] using abs_apply_le_normInfty x i

/-- Coincidence of `normInfty (x - y)` with `dist x y` on $P \to \mathbb{R}$. -/
lemma normInfty_sub_eq_dist (x y : P → ℝ) : normInfty (x - y) = dist x y := by
  rw [normInfty_eq_norm, dist_eq_norm]

/-- Grayscale box bound in $\|\cdot\|_\infty$: if $x(i) \in [0, 1]$ for all $i \in P$, then
$\|x\|_\infty \le 1$. -/
lemma normInfty_le_one_of_mem_Icc {x : P → ℝ} (hx : ∀ i : P, x i ∈ Set.Icc 0 1) :
    normInfty x ≤ 1 := by
  rw [normInfty_le_iff]; intro i
  exact abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩

/-- Grayscale box bound in $\|\cdot\|_q$: if $x(i) \in [0, 1]$ for all $i \in P$ and $0 < q$, then
$\|x\|_q \le 1$. -/
lemma normQ_le_one_of_mem_Icc {q : ℝ} (hq : 0 < q) {x : P → ℝ}
    (hx : ∀ i : P, x i ∈ Set.Icc 0 1) : normQ q x ≤ 1 :=
  (normQ_le_normInfty hq x).trans (normInfty_le_one_of_mem_Icc hx)

end NonemptyDiscreteNorms

/-- Normalized discrete inner product
$\langle u, v \rangle = \frac{1}{|P|} \sum_{i \in P} u(i) v(i)$. -/
noncomputable def normInner (u v : P → ℝ) : ℝ := (∑ i : P, u i * v i) / Fintype.card P

/-- Definitional expansion of `normInner`. -/
lemma normInner_def (u v : P → ℝ) : normInner u v = (∑ i : P, u i * v i) / Fintype.card P := rfl

@[simp, grind =]
lemma normInner_apply (u v : P → ℝ) : normInner u v = (∑ i : P, u i * v i) / Fintype.card P := rfl

/-- Symmetry of `normInner`. -/
lemma normInner_comm (u v : P → ℝ) : normInner u v = normInner v u := by
  simp only [normInner_apply, mul_comm]

/-- Left additivity of `normInner`. -/
lemma normInner_add_left (u₁ u₂ v : P → ℝ) :
    normInner (u₁ + u₂) v = normInner u₁ v + normInner u₂ v := by
  simp only [normInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

/-- Right additivity of `normInner`. -/
lemma normInner_add_right (u v₁ v₂ : P → ℝ) :
    normInner u (v₁ + v₂) = normInner u v₁ + normInner u v₂ := by
  rw [normInner_comm, normInner_add_left, normInner_comm v₁ u, normInner_comm v₂ u]

/-- Left homogeneity of `normInner`. -/
lemma normInner_smul_left (c : ℝ) (u v : P → ℝ) :
    normInner (c • u) v = c * normInner u v := by
  simp only [normInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    mul_div_assoc]

/-- Right homogeneity of `normInner`. -/
lemma normInner_smul_right (c : ℝ) (u v : P → ℝ) :
    normInner u (c • v) = c * normInner u v := by
  rw [normInner_comm, normInner_smul_left, normInner_comm]

/-- Identity $\langle u, u \rangle = \|u\|_2^2$ for the normalized inner product. -/
lemma normInner_self_eq_normQ_two_sq (u : P → ℝ) : normInner u u = (normQ 2 u) ^ 2 := by
  rw [normInner_apply, normQ_two_sq_eq]; simp only [sq]

/-- Cauchy--Schwarz inequality $|\langle u, v \rangle| \le \|u\|_2 \|v\|_2$. -/
theorem abs_normInner_le (u v : P → ℝ) : |normInner u v| ≤ normQ 2 u * normQ 2 v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P) (fun i ↦ |u i|)
    (fun i ↦ |v i|)
  have h1 : |∑ i : P, u i * v i| ≤ ∑ i : P, |u i| * |v i| := by
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i : P ↦ u i * v i) Finset.univ
  have h2 : (∑ i : P, u i * v i) ^ 2 ≤ (∑ i : P, |u i| * |v i|) ^ 2 := by
    rw [← sq_abs (∑ i : P, u i * v i)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq : (normInner u v) ^ 2 ≤ (normQ 2 u * normQ 2 v) ^ 2 := by
    rw [normInner_apply, div_pow, mul_pow, normQ_two_sq_eq, normQ_two_sq_eq]
    simp only [sq_abs] at hcs
    calc (∑ i : P, u i * v i) ^ 2 / (Fintype.card P : ℝ) ^ 2
        ≤ (∑ i : P, |u i| * |v i|) ^ 2 / (Fintype.card P : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ ((∑ i : P, (u i) ^ 2) * ∑ i : P, (v i) ^ 2) / (Fintype.card P : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = ((∑ i : P, (u i) ^ 2) / Fintype.card P) * ((∑ i : P, (v i) ^ 2) / Fintype.card P) := by
          ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (normQ_nonneg 2 u) (normQ_nonneg 2 v)))

/-- Normalized $\ell^q$ point-to-set distance
$\mathrm{dist}_q(x, U) = \inf_{u \in U} \|x - u\|_q$. -/
noncomputable def distQ (q : ℝ) (x : P → ℝ) (U : Set (P → ℝ)) : ℝ :=
  sInf ((fun u ↦ normQ q (x - u)) '' U)

/-- Definitional expansion of `distQ`. -/
lemma distQ_def (q : ℝ) (x : P → ℝ) (U : Set (P → ℝ)) :
    distQ q x U = sInf ((fun u ↦ normQ q (x - u)) '' U) := rfl

/-- Nonnegativity of `distQ`. -/
lemma distQ_nonneg (q : ℝ) (x : P → ℝ) (U : Set (P → ℝ)) :
    0 ≤ distQ q x U := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  exact normQ_nonneg q (x - u)

/-- Upper bound $\mathrm{dist}_q(x, U) \le \|x - u\|_q$ for every $u \in U$. -/
lemma distQ_le_normQ (q : ℝ) (x : P → ℝ) {U : Set (P → ℝ)} {u : P → ℝ} (hu : u ∈ U) :
    distQ q x U ≤ normQ q (x - u) := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact normQ_nonneg q (x - v)

/-- Antitonicity of `distQ` with respect to set inclusion on nonempty sets. -/
lemma distQ_mono_set (q : ℝ) (x : P → ℝ) {U₁ U₂ : Set (P → ℝ)} (hsub : U₁ ⊆ U₂)
    (hU₁ : U₁.Nonempty) : distQ q x U₂ ≤ distQ q x U₁ := by
  refine csInf_le_csInf ⟨0, ?_⟩ (hU₁.image _) (Set.image_mono hsub)
  rintro _ ⟨v, _, rfl⟩
  exact normQ_nonneg q (x - v)

end DiscreteNorms

/-! ### 2. Pixel Grids and Spatial Graphs -/

section SpatialGraphs

/-- Manhattan ($\ell^1$) distance $|p_1 - q_1| + |p_2 - q_2|$ between two 2D integer points. -/
def manhattanDist (p q : ℤ × ℤ) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

/-- Definitional expansion of `manhattanDist`. -/
lemma manhattanDist_def (p q : ℤ × ℤ) :
    manhattanDist p q = (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := rfl

@[simp, grind =]
lemma manhattanDist_self (p : ℤ × ℤ) : manhattanDist p p = 0 := by simp [manhattanDist_def]

/-- Symmetry of `manhattanDist`. -/
lemma manhattanDist_comm (p q : ℤ × ℤ) : manhattanDist p q = manhattanDist q p := by
  simp only [manhattanDist_def, ← Int.natAbs_neg (p.1 - q.1), ← Int.natAbs_neg (p.2 - q.2),
    neg_sub]

@[simp, grind =]
lemma manhattanDist_eq_zero_iff {p q : ℤ × ℤ} : manhattanDist p q = 0 ↔ p = q := by
  simp only [manhattanDist_def, Nat.add_eq_zero_iff, Int.natAbs_eq_zero, sub_eq_zero, Prod.ext_iff]

private def manhattanOffsetBall (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter fun d ↦
    0 < d.1.natAbs + d.2.natAbs ∧ d.1.natAbs + d.2.natAbs ≤ R

private lemma mem_manhattanOffsetBall_iff {R : ℕ} {d : ℤ × ℤ} :
    d ∈ manhattanOffsetBall R ↔ 0 < d.1.natAbs + d.2.natAbs ∧ d.1.natAbs + d.2.natAbs ≤ R := by
  simp only [manhattanOffsetBall, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hpos, hle⟩ ↦ ⟨⟨?_, ?_⟩, hpos, hle⟩⟩
  · have h1 : (d.1.natAbs : ℤ) ≤ R := Int.ofNat_le.mpr (le_trans (Nat.le_add_right _ _) hle)
    rw [Int.natCast_natAbs] at h1; exact ⟨by omega, by omega⟩
  · have h2 : (d.2.natAbs : ℤ) ≤ R := Int.ofNat_le.mpr (le_trans (Nat.le_add_left _ _) hle)
    rw [Int.natCast_natAbs] at h2; exact ⟨by omega, by omega⟩

private def manhattanSphereMap (k : ℕ) (p : Fin 4 × Fin (k + 1)) : ℤ × ℤ :=
  match p.1 with
  | 0 => (p.2.val, k + 1 - p.2.val)
  | 1 => (-((k + 1 - p.2.val : ℕ) : ℤ), p.2.val)
  | 2 => (-(p.2.val : ℤ), -((k + 1 - p.2.val : ℕ) : ℤ))
  | 3 => (k + 1 - p.2.val, -(p.2.val : ℤ))

private lemma card_manhattanOffsetBall_le (R : ℕ) :
    (manhattanOffsetBall R).card ≤ 2 * R * (R + 1) := by
  induction R with
  | zero =>
    have hempty : manhattanOffsetBall 0 = ∅ := by
      ext d; simp only [mem_manhattanOffsetBall_iff, Finset.notMem_empty, iff_false]; omega
    simp [hempty]
  | succ k ih =>
    let sphere : Finset (ℤ × ℤ) :=
      (manhattanOffsetBall (k + 1)).filter fun d ↦ d.1.natAbs + d.2.natAbs = k + 1
    have hsub : manhattanOffsetBall (k + 1) ⊆ manhattanOffsetBall k ∪ sphere := by
      intro d hd; rw [Finset.mem_union, mem_manhattanOffsetBall_iff]
      have hd' := mem_manhattanOffsetBall_iff.mp hd
      rcases eq_or_lt_of_le hd'.2 with heq | hlt
      · exact Or.inr (Finset.mem_filter.mpr ⟨hd, heq⟩)
      · exact Or.inl ⟨hd'.1, Nat.lt_succ_iff.mp hlt⟩
    have hsphere_sub : sphere ⊆ Finset.univ.image (manhattanSphereMap k) := by
      intro d hd
      have hsum : d.1.natAbs + d.2.natAbs = k + 1 := (Finset.mem_filter.mp hd).2
      rw [Finset.mem_image]
      by_cases h1p : 0 < d.1 <;> by_cases h2p : 0 < d.2
      · have h1e : (d.1.natAbs : ℤ) = d.1 := by rw [Int.natCast_natAbs, abs_of_pos h1p]
        have h2e : (d.2.natAbs : ℤ) = d.2 := by rw [Int.natCast_natAbs, abs_of_pos h2p]
        refine ⟨(0, ⟨d.1.natAbs, by omega⟩), Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;>
          simp only [manhattanSphereMap] <;> omega
      · have h1e : (d.1.natAbs : ℤ) = d.1 := by rw [Int.natCast_natAbs, abs_of_pos h1p]
        have h2e : (d.2.natAbs : ℤ) = -d.2 := by
          rw [Int.natCast_natAbs, abs_of_nonpos (not_lt.mp h2p)]
        refine ⟨(3, ⟨d.2.natAbs, by omega⟩), Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;>
          simp only [manhattanSphereMap] <;> omega
      · have h1e : (d.1.natAbs : ℤ) = -d.1 := by
          rw [Int.natCast_natAbs, abs_of_nonpos (not_lt.mp h1p)]
        have h2e : (d.2.natAbs : ℤ) = d.2 := by rw [Int.natCast_natAbs, abs_of_pos h2p]
        by_cases h1z : d.1 = 0
        · refine ⟨(0, ⟨0, Nat.succ_pos k⟩), Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;>
            simp only [manhattanSphereMap] <;> omega
        · refine ⟨(1, ⟨d.2.natAbs, by omega⟩), Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;>
            simp only [manhattanSphereMap] <;> omega
      · have h1e : (d.1.natAbs : ℤ) = -d.1 := by
          rw [Int.natCast_natAbs, abs_of_nonpos (not_lt.mp h1p)]
        have h2e : (d.2.natAbs : ℤ) = -d.2 := by
          rw [Int.natCast_natAbs, abs_of_nonpos (not_lt.mp h2p)]
        by_cases h2z : d.2 = 0
        · refine ⟨(1, ⟨0, Nat.succ_pos k⟩), Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;>
            simp only [manhattanSphereMap] <;> omega
        · refine ⟨(2, ⟨d.1.natAbs, by omega⟩), Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;>
            simp only [manhattanSphereMap] <;> omega
    have hsphere_card : sphere.card ≤ 4 * (k + 1) :=
      (Finset.card_le_card hsphere_sub).trans (Finset.card_image_le.trans (by simp))
    calc (manhattanOffsetBall (k + 1)).card
        ≤ (manhattanOffsetBall k ∪ sphere).card := Finset.card_le_card hsub
      _ ≤ (manhattanOffsetBall k).card + sphere.card := Finset.card_union_le _ _
      _ ≤ 2 * k * (k + 1) + 4 * (k + 1) := Nat.add_le_add ih hsphere_card
      _ = 2 * (k + 1) * (k + 1 + 1) := by ring

/-- Spatial pixel graph induced by `pos : P ↪ ℤ × ℤ` and Manhattan radius `R`. -/
def manhattanSpatialGraph {P : Type*} (pos : P ↪ ℤ × ℤ) (R : ℕ) : SimpleGraph P where
  Adj i j := 0 < manhattanDist (pos i) (pos j) ∧ manhattanDist (pos i) (pos j) ≤ R
  symm := ⟨fun _ _ h ↦ by rw [manhattanDist_comm]; exact h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp, grind =]
lemma manhattanSpatialGraph_adj {P : Type*} (pos : P ↪ ℤ × ℤ) (R : ℕ) (i j : P) :
    (manhattanSpatialGraph pos R).Adj i j ↔
      0 < manhattanDist (pos i) (pos j) ∧ manhattanDist (pos i) (pos j) ≤ R := Iff.rfl

/-- Decidability of adjacency for `manhattanSpatialGraph`. -/
instance instDecidableRelManhattanSpatialGraphAdj {P : Type*} (pos : P ↪ ℤ × ℤ) (R : ℕ) :
    DecidableRel (manhattanSpatialGraph pos R).Adj := fun i j ↦
  decidable_of_iff (0 < manhattanDist (pos i) (pos j) ∧ manhattanDist (pos i) (pos j) ≤ R)
    (manhattanSpatialGraph_adj pos R i j).symm

/-- Dimension-free spatial degree bound: every pixel has
at most $2 R (R + 1)$ neighbors. -/
theorem card_neighborFinset_manhattanSpatialGraph_le {P : Type*} [Fintype P]
    (pos : P ↪ ℤ × ℤ) (R : ℕ) :
    ∀ i : P, ((manhattanSpatialGraph pos R).neighborFinset i).card ≤ 2 * R * (R + 1) := by
  intro i
  let f : P → ℤ × ℤ := fun j ↦ ((pos j).1 - (pos i).1, (pos j).2 - (pos i).2)
  have hinj : Set.InjOn f ((manhattanSpatialGraph pos R).neighborFinset i : Set P) := by
    intro j₁ _ j₂ _ h; apply pos.injective; ext
    · have h1 := congrArg Prod.fst h; dsimp only [f] at h1; omega
    · have h2 := congrArg Prod.snd h; dsimp only [f] at h2; omega
  have hmap : ∀ j ∈ (manhattanSpatialGraph pos R).neighborFinset i,
      f j ∈ manhattanOffsetBall R := fun j hj ↦ by
    rw [SimpleGraph.mem_neighborFinset, manhattanSpatialGraph_adj, manhattanDist_comm,
      manhattanDist_def] at hj
    exact mem_manhattanOffsetBall_iff.mpr hj
  exact (Finset.card_le_card_of_injOn f hmap hinj).trans (card_manhattanOffsetBall_le R)

/-- Periodic Manhattan distance on `(ZMod n) × (ZMod n)`. -/
def torusManhattanDist (n : ℕ) (p q : ZMod n × ZMod n) : ℕ :=
  min (p.1 - q.1).val (n - (p.1 - q.1).val) + min (p.2 - q.2).val (n - (p.2 - q.2).val)

/-- Definitional expansion of `torusManhattanDist`. -/
lemma torusManhattanDist_def (n : ℕ) (p q : ZMod n × ZMod n) :
    torusManhattanDist n p q =
      min (p.1 - q.1).val (n - (p.1 - q.1).val) + min (p.2 - q.2).val (n - (p.2 - q.2).val) := rfl

@[simp, grind =]
lemma torusManhattanDist_self (n : ℕ) (p : ZMod n × ZMod n) :
    torusManhattanDist n p p = 0 := by simp [torusManhattanDist_def]

private lemma min_val_neg_sub_val (n : ℕ) (x : ZMod n) :
    min (-x).val (n - (-x).val) = min x.val (n - x.val) := by
  cases n with
  | zero => simp
  | succ m =>
    have hlt : x.val < m + 1 := ZMod.val_lt x
    rw [ZMod.neg_val]; split_ifs with hx
    · subst hx; simp
    · have hsub : m + 1 - (m + 1 - x.val) = x.val := by omega
      rw [hsub, min_comm]

/-- Symmetry of `torusManhattanDist`. -/
lemma torusManhattanDist_comm (n : ℕ) (p q : ZMod n × ZMod n) :
    torusManhattanDist n p q = torusManhattanDist n q p := by
  rw [torusManhattanDist_def, torusManhattanDist_def, ← neg_sub p.1 q.1, ← neg_sub p.2 q.2,
    min_val_neg_sub_val, min_val_neg_sub_val]

/-- For `[NeZero n]`, `torusManhattanDist n p q = 0` if and only if $p = q$. -/
lemma torusManhattanDist_eq_zero_iff {n : ℕ} [NeZero n] {p q : ZMod n × ZMod n} :
    torusManhattanDist n p q = 0 ↔ p = q := by
  rw [torusManhattanDist_def, Nat.add_eq_zero_iff]
  have hcomp (x : ZMod n) : min x.val (n - x.val) = 0 ↔ x = 0 := by
    have hlt := ZMod.val_lt x; rw [← ZMod.val_eq_zero]
    rcases le_total x.val (n - x.val) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; omega
  rw [hcomp, hcomp, sub_eq_zero, sub_eq_zero, Prod.ext_iff]

/-- Periodic Manhattan graph on `(ZMod n) × (ZMod n)` with radius `R`. -/
def torusManhattanGraph (n R : ℕ) : SimpleGraph (ZMod n × ZMod n) where
  Adj p q := 0 < torusManhattanDist n p q ∧ torusManhattanDist n p q ≤ R
  symm := ⟨fun _ _ h ↦ by rw [torusManhattanDist_comm]; exact h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp, grind =]
lemma torusManhattanGraph_adj (n R : ℕ) (p q : ZMod n × ZMod n) :
    (torusManhattanGraph n R).Adj p q ↔
      0 < torusManhattanDist n p q ∧ torusManhattanDist n p q ≤ R := Iff.rfl

/-- Decidability of adjacency for `torusManhattanGraph`. -/
instance instDecidableRelTorusManhattanGraphAdj (n R : ℕ) :
    DecidableRel (torusManhattanGraph n R).Adj := fun p q ↦
  decidable_of_iff (0 < torusManhattanDist n p q ∧ torusManhattanDist n p q ≤ R)
    (torusManhattanGraph_adj n R p q).symm

/-- Symmetric integer representative of `d : ZMod n` in `[-n/2, n/2]`. -/
def zmodSignedRep (n : ℕ) (d : ZMod n) : ℤ :=
  if d.val ≤ n - d.val then (d.val : ℤ) else -((n - d.val : ℕ) : ℤ)

/-- Casting `zmodSignedRep n d` back to `ZMod n` recovers `d`. -/
lemma zmodSignedRep_cast {n : ℕ} [NeZero n] (d : ZMod n) :
    ((zmodSignedRep n d : ℤ) : ZMod n) = d := by
  unfold zmodSignedRep; have hlt := ZMod.val_lt d
  split_ifs
  · simp
  · rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub,
      ZMod.natCast_zmod_val, neg_neg]

/-- Natural absolute value of `zmodSignedRep n d`. -/
lemma zmodSignedRep_natAbs {n : ℕ} (d : ZMod n) :
    (zmodSignedRep n d).natAbs = min d.val (n - d.val) := by
  unfold zmodSignedRep
  split_ifs with h
  · rw [Int.natAbs_natCast, min_eq_left h]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge h)]

/-- Symmetric half-period bound $2 |zmodSignedRep\ n\ d| \le n$. -/
lemma two_mul_abs_zmodSignedRep_le (n : ℕ) (d : ZMod n) :
    2 * |(zmodSignedRep n d : ℝ)| ≤ (n : ℝ) := by
  have habs : |(zmodSignedRep n d : ℝ)| = ((zmodSignedRep n d).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, zmodSignedRep_natAbs]
  exact_mod_cast (by omega : 2 * min d.val (n - d.val) ≤ n)

/-- Dimension-free spatial degree bound on `torusManhattanGraph` for `[NeZero n]`. -/
theorem card_neighborFinset_torusManhattanGraph_le (n R : ℕ) [NeZero n] :
    ∀ p : ZMod n × ZMod n,
      ((torusManhattanGraph n R).neighborFinset p).card ≤ 2 * R * (R + 1) := by
  intro p
  let f : ZMod n × ZMod n → ℤ × ℤ :=
    fun q ↦ (zmodSignedRep n (q.1 - p.1), zmodSignedRep n (q.2 - p.2))
  have hinj :
      Set.InjOn f ((torusManhattanGraph n R).neighborFinset p : Set (ZMod n × ZMod n)) := by
    intro q₁ _ q₂ _ h
    have h1 := congrArg (fun z : ℤ × ℤ ↦ ((z.1 : ZMod n) + p.1, (z.2 : ZMod n) + p.2)) h
    simpa [f, zmodSignedRep_cast, Prod.ext_iff] using h1
  have hmap : ∀ q ∈ (torusManhattanGraph n R).neighborFinset p,
      f q ∈ manhattanOffsetBall R := fun q hq ↦ by
    rw [SimpleGraph.mem_neighborFinset, torusManhattanGraph_adj, torusManhattanDist_comm,
      torusManhattanDist_def] at hq
    rw [mem_manhattanOffsetBall_iff]
    simpa only [f, zmodSignedRep_natAbs] using hq
  exact (Finset.card_le_card_of_injOn f hmap hinj).trans (card_manhattanOffsetBall_le R)

end SpatialGraphs

end Papers.arxiv_2607_17313
