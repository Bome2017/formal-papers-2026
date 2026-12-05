module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.TransConv
public import Papers.arxiv_2602_00322.Structural

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Discrete Bourgain–Morrey Spaces: $\ell^1(\mathbb{Z})$-Convolution and Module Structure

This module formalizes the complete $\ell^1(\mathbb{Z})$-convolution algebra laws, the discrete
convolution inequality on `BourgainMorreySeq p q r` (Lemma 3.7(ii)), the Banach
$\ell^1(\mathbb{Z})$-module action and continuous convolution operators
`BourgainMorreySeq.convCLM` (Section 7), and an explicit interior-parameter counterexample showing
that the dyadic norm satisfies a quasi-submultiplicative bound rather than constant-$1$
submultiplicativity when $r \ne p$, all under standard Lean axioms.

## Main declarations

* **Complete $\ell^1(\mathbb{Z})$-convolution algebra**:
  `lpOneConv_add_left`, `lpOneConv_add_right`, `lpOneConv_smul_left`, `lpOneConv_smul_right`,
  `lpOneConv_zero_left`, `lpOneConv_zero_right`, `lpOneConv_neg_left`, `lpOneConv_neg_right`,
  `lpOneConv_sub_left`, `lpOneConv_sub_right`, `lpOneConv_assoc`.
* **Convolution inequality on `BourgainMorreySeq p q r`**:
  `summable_abs_mul_conv_bm`, `summable_conv_bm`, `centeredENorm_seqConv_le`,
  `dyadicLengthENorm_seqConv_le`, `MemBourgainMorrey.conv`, `BourgainMorreySeq.conv`,
  `centeredNorm_conv_le`, `dyadicLengthNorm_conv_le`, `BourgainMorreySeq.norm_conv_le`,
  `BourgainMorreySeq.norm_conv_le_self`.
* **Banach $\ell^1(\mathbb{Z})$-module algebra and convolution operators**:
  `BourgainMorreySeq.conv_add_left`, `BourgainMorreySeq.conv_add_right`,
  `BourgainMorreySeq.conv_smul_left`, `BourgainMorreySeq.conv_smul_right`,
  `BourgainMorreySeq.conv_zero_left`, `BourgainMorreySeq.conv_zero_right`,
  `BourgainMorreySeq.conv_neg_left`, `BourgainMorreySeq.conv_neg_right`,
  `BourgainMorreySeq.conv_single`, `BourgainMorreySeq.conv_single_zero`,
  `BourgainMorreySeq.conv_assoc`, `BourgainMorreySeq.convCLM`, `BourgainMorreySeq.convCLM_apply`,
  `BourgainMorreySeq.convCLM_single_zero`, `BourgainMorreySeq.convCLM_lpOneConv`,
  `BourgainMorreySeq.norm_convCLM_le`, `BourgainMorreySeq.norm_convCLM_le_self`,
  `centeredNorm_convCLM_apply_le`, `dyadicLengthNorm_convCLM_apply_le`.
* **Dyadic norm counterexample**:
  `exists_dyadic_norm_conv_gt_mul` at $p = 1$, $q = 2$, $r = 2$.

## Source correspondence

* Section 3.2, Lemma 3.7(ii): `MemBourgainMorrey.conv`, `centeredNorm_conv_le`,
  `dyadicLengthNorm_conv_le`, `BourgainMorreySeq.norm_conv_le`,
  `BourgainMorreySeq.norm_conv_le_self`, `exists_dyadic_norm_conv_gt_mul`.
* Section 7.2 (Convolution operators and $\ell^1$-module structure): `BourgainMorreySeq.conv`,
  `BourgainMorreySeq.conv_assoc`, `BourgainMorreySeq.convCLM`,
  `BourgainMorreySeq.convCLM_lpOneConv`, `BourgainMorreySeq.norm_convCLM_le`.
-/

public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 1: Complete $\ell^1(\mathbb{Z})$-convolution algebra laws -/

private theorem summable_abs_lpOne (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    Summable fun n : ℤ ↦ |y n| := by
  simpa [Real.norm_eq_abs] using (lp.memℓp y).summable (by simp)

private theorem norm_lpOne_eq_tsum_abs (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖y‖ = ∑' n : ℤ, |y n| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one]

private theorem summable_abs_mul_of_bounded {x : ℤ → ℝ} {M : ℝ} (hx : ∀ l : ℤ, |x l| ≤ M)
    (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    Summable fun n : ℤ ↦ |x (k - n) * y n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    ((summable_abs_lpOne y).mul_left M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx (k - n)) (abs_nonneg _)

private theorem summable_mul_of_bounded {x : ℤ → ℝ} {M : ℝ} (hx : ∀ l : ℤ, |x l| ≤ M)
    (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    Summable fun n : ℤ ↦ x (k - n) * y n :=
  (summable_abs_mul_of_bounded hx y k).of_abs

private theorem abs_apply_le_norm_lpOne (x : lp (fun _ : ℤ ↦ ℝ) 1) (l : ℤ) :
    |x l| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) x l

private theorem seqConv_assoc_of_bounded {x : ℤ → ℝ} {M : ℝ} (hx : ∀ l : ℤ, |x l| ≤ M)
    (y z : lp (fun _ : ℤ ↦ ℝ) 1) :
    seqConv (seqConv x y) z = seqConv x (lpOneConv y z) := by
  ext k
  let F : ℤ × ℤ → ℝ := fun p ↦ x (k - (p.2 + p.1)) * y p.2 * z p.1
  have hprod_yz : Summable fun p : ℤ × ℤ ↦ |z p.1| * |y p.2| :=
    (summable_abs_lpOne z).mul_of_nonneg (summable_abs_lpOne y)
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hF_abs : Summable fun p : ℤ × ℤ ↦ |F p| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) (hprod_yz.mul_left M)
    dsimp [F]
    rw [abs_mul, abs_mul, mul_assoc, mul_comm |y p.2| |z p.1|]
    exact mul_le_mul_of_nonneg_right (hx _) (by positivity)
  have hF : Summable F := hF_abs.of_abs
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun sn ↦ (sn.2, sn.1 - sn.2)
      invFun := fun nm ↦ (nm.2 + nm.1, nm.1)
      left_inv := fun ⟨s, n⟩ ↦ Prod.ext (sub_add_cancel s n) rfl
      right_inv := fun ⟨n, m⟩ ↦ Prod.ext rfl (add_sub_cancel_right m n) }
  have hG : Summable (F ∘ e) := e.summable_iff.mpr hF
  have hLHS : seqConv (seqConv x y) z k = ∑' p : ℤ × ℤ, F p := by
    rw [hF.tsum_prod' fun n ↦ hF.prod_factor n, seqConv_apply]
    refine tsum_congr fun n ↦ ?_
    rw [seqConv_apply, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp [F]; rw [sub_sub, add_comm n m]
  have hRHS : seqConv x (lpOneConv y z) k = ∑' p : ℤ × ℤ, (F ∘ e) p := by
    rw [hG.tsum_prod' fun s ↦ hG.prod_factor s, seqConv_apply]
    refine tsum_congr fun s ↦ ?_
    rw [lpOneConv_apply, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [Function.comp_def, F, e]; rw [sub_add_cancel, mul_assoc]
  rw [hLHS, hRHS]
  exact (e.tsum_eq F).symm

/-- Left additivity of $\ell^1(\mathbb{Z})$-convolution. -/
theorem lpOneConv_add_left (x₁ x₂ y : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv (x₁ + x₂) y = lpOneConv x₁ y + lpOneConv x₂ y := by
  ext k
  simp only [lpOneConv_apply, lp.coeFn_add, Pi.add_apply, add_mul]
  exact (summable_mul_of_bounded (abs_apply_le_norm_lpOne x₁) y k).tsum_add
    (summable_mul_of_bounded (abs_apply_le_norm_lpOne x₂) y k)

/-- Right additivity of $\ell^1(\mathbb{Z})$-convolution. -/
theorem lpOneConv_add_right (x y₁ y₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv x (y₁ + y₂) = lpOneConv x y₁ + lpOneConv x y₂ := by
  rw [lpOneConv_comm, lpOneConv_add_left, lpOneConv_comm y₁ x, lpOneConv_comm y₂ x]

/-- Left scalar homogeneity of $\ell^1(\mathbb{Z})$-convolution. -/
theorem lpOneConv_smul_left (c : ℝ) (x y : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv (c • x) y = c • lpOneConv x y := by
  ext k
  simp only [lpOneConv_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Right scalar homogeneity of $\ell^1(\mathbb{Z})$-convolution. -/
theorem lpOneConv_smul_right (c : ℝ) (x y : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv x (c • y) = c • lpOneConv x y := by
  rw [lpOneConv_comm, lpOneConv_smul_left, lpOneConv_comm]

/-- Left zero law for $\ell^1(\mathbb{Z})$-convolution. -/
@[simp]
theorem lpOneConv_zero_left (y : lp (fun _ : ℤ ↦ ℝ) 1) : lpOneConv 0 y = 0 := by
  ext k; simp [lpOneConv_apply]

/-- Right zero law for $\ell^1(\mathbb{Z})$-convolution. -/
@[simp]
theorem lpOneConv_zero_right (x : lp (fun _ : ℤ ↦ ℝ) 1) : lpOneConv x 0 = 0 := by
  rw [lpOneConv_comm, lpOneConv_zero_left]

/-- Left negation law for $\ell^1(\mathbb{Z})$-convolution. -/
@[simp]
theorem lpOneConv_neg_left (x y : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv (-x) y = -lpOneConv x y := by
  simpa only [neg_one_smul] using lpOneConv_smul_left (-1) x y

/-- Right negation law for $\ell^1(\mathbb{Z})$-convolution. -/
@[simp]
theorem lpOneConv_neg_right (x y : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv x (-y) = -lpOneConv x y := by
  rw [lpOneConv_comm, lpOneConv_neg_left, lpOneConv_comm]

/-- Left subtraction law for $\ell^1(\mathbb{Z})$-convolution. -/
theorem lpOneConv_sub_left (x₁ x₂ y : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv (x₁ - x₂) y = lpOneConv x₁ y - lpOneConv x₂ y := by
  rw [sub_eq_add_neg, lpOneConv_add_left, lpOneConv_neg_left, ← sub_eq_add_neg]

/-- Right subtraction law for $\ell^1(\mathbb{Z})$-convolution. -/
theorem lpOneConv_sub_right (x y₁ y₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv x (y₁ - y₂) = lpOneConv x y₁ - lpOneConv x y₂ := by
  rw [sub_eq_add_neg, lpOneConv_add_right, lpOneConv_neg_right, ← sub_eq_add_neg]

/-- Associativity of $\ell^1(\mathbb{Z})$-convolution. -/
theorem lpOneConv_assoc (x y z : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv (lpOneConv x y) z = lpOneConv x (lpOneConv y z) := by
  ext k
  exact congr_fun (seqConv_assoc_of_bounded (abs_apply_le_norm_lpOne x) y z) k

/-! ### Section 2: Summability and equivalent-norm convolution inequalities (Lemma 3.6(ii)) -/

section ConvolutionBounds

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Absolute summability of the convolution series $n \mapsto x_{k - n} y_n$ for
$x \in \ell^p_{q, r}(\mathbb{Z})$ and $y \in \ell^1(\mathbb{Z})$. -/
theorem summable_abs_mul_conv_bm (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1)
    (k : ℤ) :
    Summable fun n : ℤ ↦ |x (k - n) * y n| :=
  summable_abs_mul_of_bounded (BourgainMorreySeq.norm_apply_le_norm x) y k

/-- Summability of the convolution series $n \mapsto x_{k - n} y_n$ for
$x \in \ell^p_{q, r}(\mathbb{Z})$ and $y \in \ell^1(\mathbb{Z})$. -/
theorem summable_conv_bm (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    Summable fun n : ℤ ↦ x (k - n) * y n :=
  (summable_abs_mul_conv_bm x y k).of_abs

private def absBM (x : BourgainMorreySeq p q r) : BourgainMorreySeq p q r :=
  ⟨fun l ↦ |x l|, x.mem.of_abs_le fun l ↦ by rw [abs_abs]⟩

private def convAbsPartial (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) (F : Finset ℤ) :
    BourgainMorreySeq p q r :=
  ∑ n ∈ F, |y n| • BourgainMorreySeq.shift hpq hp n (absBM x)

private theorem convAbsPartial_apply (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) (F : Finset ℤ) (k : ℤ) :
    convAbsPartial hpq hp x y F k = ∑ n ∈ F, |y n| * |x (k - n)| := by
  rw [convAbsPartial, BourgainMorreySeq.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [BourgainMorreySeq.smul_apply, BourgainMorreySeq.shift_apply]
  rfl

private theorem tendsto_convAbsPartial (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    Tendsto (fun F : Finset ℤ ↦ convAbsPartial hpq hp x y F k) atTop
      (𝓝 (∑' n : ℤ, |y n| * |x (k - n)|)) := by
  have hsum : Summable fun n : ℤ ↦ |y n| * |x (k - n)| :=
    (summable_abs_mul_conv_bm x y k).congr fun n ↦ by rw [abs_mul, mul_comm]
  have hhas : Tendsto (fun F : Finset ℤ ↦ ∑ n ∈ F, |y n| * |x (k - n)|) atTop
      (𝓝 (∑' n : ℤ, |y n| * |x (k - n)|)) := hsum.hasSum
  exact hhas.congr fun F ↦ (convAbsPartial_apply hpq hp x y F k).symm

private theorem abs_seqConv_le_tsum_abs (x : BourgainMorreySeq p q r)
    (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    |seqConv x y k| ≤ ∑' n : ℤ, |y n| * |x (k - n)| := by
  have hsum : Summable fun n : ℤ ↦ ‖x (k - n) * y n‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_mul_conv_bm x y k
  have hle := norm_tsum_le_tsum_norm hsum
  simpa only [seqConv_apply, Real.norm_eq_abs, abs_mul, mul_comm] using hle

private theorem tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [Fact (1 ≤ p)] in
private theorem tendsto_weighted_abs_rpow {u : Finset ℤ → ℤ → ℝ} {g : ℤ → ℝ}
    (hu : ∀ l : ℤ, Tendsto (fun F : Finset ℤ ↦ u F l) atTop (𝓝 (g l)))
    (w : ℝ) {α : ℝ} (hα : 0 ≤ α) (S : Finset ℤ) :
    Tendsto (fun F : Finset ℤ ↦ w * (∑ l ∈ S, |u F l| ^ p.toReal) ^ α) atTop
      (𝓝 (w * (∑ l ∈ S, |g l| ^ p.toReal) ^ α)) := by
  have hsum : Tendsto (fun F : Finset ℤ ↦ ∑ l ∈ S, |u F l| ^ p.toReal) atTop
      (𝓝 (∑ l ∈ S, |g l| ^ p.toReal)) :=
    tendsto_finset_sum_real S fun l _ ↦
      ((Real.continuous_rpow_const ENNReal.toReal_nonneg).tendsto |g l|).comp
        ((continuous_abs.tendsto (g l)).comp (hu l))
  exact (((Real.continuous_rpow_const hα).tendsto _).comp hsum).const_mul w

private theorem convAbsPartial_seminorm_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (N : (ℤ → ℝ) → ℝ)
    (hN_nn : ∀ z, 0 ≤ N z)
    (hN_zero : N ⇑(0 : BourgainMorreySeq p q r) = 0)
    (hN_add : ∀ a b : BourgainMorreySeq p q r, N ⇑(a + b) ≤ N ⇑a + N ⇑b)
    (hN_smul : ∀ (c : ℝ) (z : ℤ → ℝ), N (fun l ↦ c * z l) = |c| * N z)
    (hN_shift : ∀ (n : ℤ) (z : ℤ → ℝ), N (seqShift n z) = N z)
    (hN_abs : ∀ z : BourgainMorreySeq p q r, N (fun l ↦ |z l|) ≤ N ⇑z)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) (F : Finset ℤ) :
    N ⇑(convAbsPartial hpq hp x y F) ≤ ‖y‖ * N ⇑x := by
  have hsum_le : N ⇑(convAbsPartial hpq hp x y F) ≤ (∑ n ∈ F, |y n|) * N ⇑x := by
    induction F using Finset.induction_on with
    | empty =>
      have h0 : convAbsPartial hpq hp x y ∅ = 0 := by simp [convAbsPartial]
      rw [h0, hN_zero, Finset.sum_empty, zero_mul]
    | insert a s ha ih =>
      have hins : convAbsPartial hpq hp x y (insert a s) =
          |y a| • BourgainMorreySeq.shift hpq hp a (absBM x) +
            convAbsPartial hpq hp x y s := by
        simp only [convAbsPartial, Finset.sum_insert ha]
      rw [hins, Finset.sum_insert ha, add_mul]
      refine (hN_add _ _).trans (add_le_add ?_ ih)
      have hcoe : ⇑(|y a| • BourgainMorreySeq.shift hpq hp a (absBM x)) =
          fun l ↦ |y a| * seqShift a (⇑(absBM x)) l := by
        ext l
        simp [BourgainMorreySeq.smul_apply, BourgainMorreySeq.shift_apply, seqShift_apply]
      rw [hcoe, hN_smul, abs_abs, hN_shift]
      exact mul_le_mul_of_nonneg_left (hN_abs x) (abs_nonneg _)
  refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (hN_nn ⇑x))
  rw [norm_lpOne_eq_tsum_abs]
  exact (summable_abs_lpOne y).sum_le_tsum F fun _ _ ↦ abs_nonneg _

omit [Fact (1 ≤ p)] in
private theorem weighted_enorm_limit_le
    (wInf wFin : ℕ → ℝ) (hwFin : ∀ N, 0 ≤ wFin N) (I : ℕ × ℤ → Finset ℤ)
    {u : Finset ℤ → ℤ → ℝ} {g : ℤ → ℝ}
    (hu : ∀ l : ℤ, Tendsto (fun F : Finset ℤ ↦ u F l) atTop (𝓝 (g l)))
    {C : ℝ} (hC : 0 ≤ C)
    (hF_enn : ∀ F : Finset ℤ,
      (if r = ∞ then
        ⨆ Nm : ℕ × ℤ, ENNReal.ofReal
          (wInf Nm.1 * (∑ l ∈ I Nm, |u F l| ^ p.toReal) ^ (1 / p.toReal))
      else
        (∑' Nm : ℕ × ℤ, ENNReal.ofReal
          (wFin Nm.1 * (∑ l ∈ I Nm, |u F l| ^ p.toReal) ^ (r.toReal / p.toReal))) ^
          (1 / r.toReal)) ≤ ENNReal.ofReal C) :
    (if r = ∞ then
      ⨆ Nm : ℕ × ℤ, ENNReal.ofReal
        (wInf Nm.1 * (∑ l ∈ I Nm, |g l| ^ p.toReal) ^ (1 / p.toReal))
    else
      (∑' Nm : ℕ × ℤ, ENNReal.ofReal
        (wFin Nm.1 * (∑ l ∈ I Nm, |g l| ^ p.toReal) ^ (r.toReal / p.toReal))) ^
        (1 / r.toReal)) ≤ ENNReal.ofReal C := by
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [↓reduceIte] at hF_enn ⊢
    refine iSup_le fun Nm ↦ ENNReal.ofReal_le_ofReal ?_
    have hF_le : ∀ F : Finset ℤ,
        wInf Nm.1 * (∑ l ∈ I Nm, |u F l| ^ p.toReal) ^ (1 / p.toReal) ≤ C := fun F ↦
      (ENNReal.ofReal_le_ofReal_iff hC).mp ((le_iSup (fun Nm' : ℕ × ℤ ↦ ENNReal.ofReal
        (wInf Nm'.1 * (∑ l ∈ I Nm', |u F l| ^ p.toReal) ^ (1 / p.toReal))) Nm).trans (hF_enn F))
    exact le_of_tendsto
      (tendsto_weighted_abs_rpow (p := p) hu (wInf Nm.1)
        (one_div_nonneg.mpr ENNReal.toReal_nonneg) (I Nm))
      (Filter.Eventually.of_forall hF_le)
  · have hr_pos : 0 < r.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
    let t : (ℤ → ℝ) → ℕ × ℤ → ℝ := fun z Nm ↦
      wFin Nm.1 * (∑ l ∈ I Nm, |z l| ^ p.toReal) ^ (r.toReal / p.toReal)
    have ht_nn : ∀ z Nm, 0 ≤ t z Nm := fun z Nm ↦
      mul_nonneg (hwFin Nm.1)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hC_eq : ENNReal.ofReal C = (ENNReal.ofReal (C ^ r.toReal)) ^ (1 / r.toReal) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC _) (one_div_nonneg.mpr hr_pos.le),
        ← Real.rpow_mul hC, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    simp only [hr, ↓reduceIte] at hF_enn ⊢
    rw [hC_eq]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hr_pos.le)
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun A ↦ ?_
    change ∑ Nm ∈ A, ENNReal.ofReal (t g Nm) ≤ ENNReal.ofReal (C ^ r.toReal)
    rw [← ENNReal.ofReal_sum_of_nonneg fun Nm _ ↦ ht_nn g Nm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hF_le : ∀ F : Finset ℤ, ∑ Nm ∈ A, t (u F) Nm ≤ C ^ r.toReal := fun F ↦ by
      have hpow : (∑' Nm : ℕ × ℤ, ENNReal.ofReal (t (u F) Nm)) ≤ ENNReal.ofReal (C ^ r.toReal) := by
        have h1 := ENNReal.rpow_le_rpow (hF_enn F) hr_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hC hr_pos.le] at h1
        exact h1
      have hsum_enn : ENNReal.ofReal (∑ Nm ∈ A, t (u F) Nm) ≤ ENNReal.ofReal (C ^ r.toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun Nm _ ↦ ht_nn _ Nm]
        exact (sum_le_tsum A).trans hpow
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC _)).mp hsum_enn
    have htend : Tendsto (fun F : Finset ℤ ↦ ∑ Nm ∈ A, t (u F) Nm) atTop (𝓝 (∑ Nm ∈ A, t g Nm)) :=
      tendsto_finset_sum_real A fun Nm _ ↦
        tendsto_weighted_abs_rpow (p := p) hu (wFin Nm.1)
          (div_nonneg hr_pos.le ENNReal.toReal_nonneg) (I Nm)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hF_le)

/-- Exact constant-$1$ convolution inequality for the scale-normalized extended centered norm
(Lemma 3.6(ii), `\label{lem:trans_conv}`). -/
theorem centeredENorm_seqConv_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    centeredENorm p q r (seqConv x y) ≤ ENNReal.ofReal ‖y‖ * centeredENorm p q r x := by
  let g : ℤ → ℝ := fun k ↦ ∑' n : ℤ, |y n| * |x (k - n)|
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k ↦ tsum_nonneg fun _ ↦ by positivity
  refine (centeredENorm_le_of_abs_le fun k ↦ ?_).trans (show centeredENorm p q r g ≤ _ from ?_)
  · rw [abs_of_nonneg (hg_nn k)]; exact abs_seqConv_le_tsum_abs x y k
  let C : ℝ := ‖y‖ * centeredNorm p q r x
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg y) (centeredNorm_nonneg p q r x)
  have hx_lt : centeredENorm p q r x < ∞ :=
    (memBourgainMorrey_iff_centeredENorm_lt_top hpq hp x).mp x.mem
  have hC_enn : ENNReal.ofReal C = ENNReal.ofReal ‖y‖ * centeredENorm p q r x := by
    rw [ENNReal.ofReal_mul (norm_nonneg y), centeredNorm_def, ENNReal.ofReal_toReal hx_lt.ne]
  rw [← hC_enn, centeredENorm_def]
  refine weighted_enorm_limit_le (p := p) (r := r)
    (fun N ↦ ((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal))
    (fun N ↦ ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2))
    (fun N ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun Nm ↦ centeredInterval Nm.2 Nm.1)
    (tendsto_convAbsPartial hpq hp x y) hC fun F ↦ ?_
  rw [← centeredENorm_def]
  have hF_lt : centeredENorm p q r (convAbsPartial hpq hp x y F) < ∞ :=
    (memBourgainMorrey_iff_centeredENorm_lt_top hpq hp _).mp (convAbsPartial hpq hp x y F).mem
  rw [← ENNReal.ofReal_toReal hF_lt.ne, ← centeredNorm_def]
  refine ENNReal.ofReal_le_ofReal (convAbsPartial_seminorm_le hpq hp (centeredNorm p q r)
    (centeredNorm_nonneg p q r) ((centeredNorm_eq_zero_iff hpq hp 0).mpr rfl)
    (centeredNorm_add_le hpq hp) (centeredNorm_smul hp) (centeredNorm_shift p q r)
    (fun z ↦ centeredNorm_le_of_abs_le hpq hp z.mem fun l ↦ by rw [abs_abs]) x y F)

/-- Exact constant-$1$ convolution inequality for the scale-normalized extended dyadic-length norm
(Lemma 3.6(ii), `\label{lem:trans_conv}`). -/
theorem dyadicLengthENorm_seqConv_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    dyadicLengthENorm p q r (seqConv x y) ≤ ENNReal.ofReal ‖y‖ * dyadicLengthENorm p q r x := by
  let g : ℤ → ℝ := fun k ↦ ∑' n : ℤ, |y n| * |x (k - n)|
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k ↦ tsum_nonneg fun _ ↦ by positivity
  refine (dyadicLengthENorm_le_of_abs_le fun k ↦ ?_).trans
    (show dyadicLengthENorm p q r g ≤ _ from ?_)
  · rw [abs_of_nonneg (hg_nn k)]; exact abs_seqConv_le_tsum_abs x y k
  let C : ℝ := ‖y‖ * dyadicLengthNorm p q r x
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg y) (dyadicLengthNorm_nonneg p q r x)
  have hx_lt : dyadicLengthENorm p q r x < ∞ :=
    (memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq hp x).mp x.mem
  have hC_enn : ENNReal.ofReal C = ENNReal.ofReal ‖y‖ * dyadicLengthENorm p q r x := by
    rw [ENNReal.ofReal_mul (norm_nonneg y), dyadicLengthNorm_def, ENNReal.ofReal_toReal hx_lt.ne]
  rw [← hC_enn, dyadicLengthENorm_def]
  refine weighted_enorm_limit_le (p := p) (r := r)
    (fun N ↦ ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal))
    (fun N ↦ ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1))
    (fun N ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun Nm ↦ centeredInterval Nm.2 (2 ^ Nm.1))
    (tendsto_convAbsPartial hpq hp x y) hC fun F ↦ ?_
  rw [← dyadicLengthENorm_def]
  have hF_lt : dyadicLengthENorm p q r (convAbsPartial hpq hp x y F) < ∞ :=
    (memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq hp _).mp (convAbsPartial hpq hp x y F).mem
  rw [← ENNReal.ofReal_toReal hF_lt.ne, ← dyadicLengthNorm_def]
  refine ENNReal.ofReal_le_ofReal (convAbsPartial_seminorm_le hpq hp (dyadicLengthNorm p q r)
    (dyadicLengthNorm_nonneg p q r) ((dyadicLengthNorm_eq_zero_iff hpq hp 0).mpr rfl)
    (dyadicLengthNorm_add_le hpq hp) (dyadicLengthNorm_smul hp) (dyadicLengthNorm_shift p q r)
    (fun z ↦ dyadicLengthNorm_le_of_abs_le hpq hp z.mem fun l ↦ by rw [abs_abs]) x y F)

/-- Closure of `MemBourgainMorrey p q r` under convolution with $\ell^1(\mathbb{Z})$ kernels
when $1 \le p \le q \le \infty$, $p < \infty$, and $1 \le r \le \infty$ (Lemma 3.6(ii)). -/
theorem MemBourgainMorrey.conv (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    MemBourgainMorrey p q r (seqConv x y) := by
  rw [memBourgainMorrey_iff_centeredENorm_lt_top hpq hp]
  have hx : centeredENorm p q r x < ∞ :=
    (memBourgainMorrey_iff_centeredENorm_lt_top hpq hp x).mp x.mem
  exact (centeredENorm_seqConv_le hpq hp x y).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)

end ConvolutionBounds

/-! ### Section 3: Discrete convolution on `BourgainMorreySeq` and norm bounds -/

section BourgainMorreyConv

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Discrete convolution $x * y \in \ell^p_{q, r}(\mathbb{Z})$ of $x \in \ell^p_{q, r}(\mathbb{Z})$
with an $\ell^1(\mathbb{Z})$ kernel $y$ (Lemma 3.6(ii), `\label{lem:trans_conv}`). -/
def BourgainMorreySeq.conv (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) : BourgainMorreySeq p q r :=
  ⟨seqConv ⇑x ⇑y, MemBourgainMorrey.conv hpq hp x y⟩

/-- Coordinate formula for `BourgainMorreySeq.conv`. -/
@[simp, grind =]
theorem BourgainMorreySeq.conv_apply (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    BourgainMorreySeq.conv hpq hp x y k = ∑' n : ℤ, x (k - n) * y n := by
  simp only [BourgainMorreySeq.conv, BourgainMorreySeq.mk_apply, seqConv_apply]

/-- Underlying sequence of `BourgainMorreySeq.conv hpq hp x y`. -/
theorem BourgainMorreySeq.coe_conv (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ⇑(BourgainMorreySeq.conv hpq hp x y) = seqConv ⇑x ⇑y := by
  ext k; exact BourgainMorreySeq.conv_apply hpq hp x y k

/-- Constant-$1$ convolution inequality for `centeredNorm` (Lemma 3.6(ii)). -/
theorem centeredNorm_conv_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    centeredNorm p q r (BourgainMorreySeq.conv hpq hp x y) ≤ ‖y‖ * centeredNorm p q r x := by
  have hx : centeredENorm p q r x ≠ ∞ :=
    ((memBourgainMorrey_iff_centeredENorm_lt_top hpq hp x).mp x.mem).ne
  simp only [centeredNorm_def, BourgainMorreySeq.coe_conv]
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (centeredENorm_seqConv_le hpq hp x y)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg y)] using h1

/-- Constant-$1$ convolution inequality for `dyadicLengthNorm` (Lemma 3.6(ii)). -/
theorem dyadicLengthNorm_conv_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    dyadicLengthNorm p q r (BourgainMorreySeq.conv hpq hp x y) ≤
      ‖y‖ * dyadicLengthNorm p q r x := by
  have hx : dyadicLengthENorm p q r x ≠ ∞ :=
    ((memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq hp x).mp x.mem).ne
  simp only [dyadicLengthNorm_def, BourgainMorreySeq.coe_conv]
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (dyadicLengthENorm_seqConv_le hpq hp x y)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg y)] using h1

namespace BourgainMorreySeq

/-- Explicit quasi-submultiplicative convolution bound for the dyadic norm on
`BourgainMorreySeq p q r` (Lemma 3.6(ii)). -/
theorem norm_conv_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖conv hpq hp x y‖ ≤
      25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖y‖ * ‖x‖ := by
  have h1 := norm_le_mul_centeredNorm hpq hp (conv hpq hp x y)
  have h2 := centeredNorm_conv_le hpq hp x y
  have h3 := centeredNorm_le_mul_norm hpq hp x
  have hpos : (0 : ℝ) ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
      (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) := by positivity
  calc ‖conv hpq hp x y‖
      ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
          (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) *
            centeredNorm p q r (conv hpq hp x y) := h1
    _ ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
          (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) *
            (‖y‖ * centeredNorm p q r x) := mul_le_mul_of_nonneg_left h2 hpos
    _ ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
          (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) *
            (‖y‖ * (25 * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg y)) hpos
    _ = _ := by ring

/-- Exact constant-$1$ convolution inequality for the dyadic norm when $r = p$
($1 \le p \le q \le \infty$, $p < \infty$). -/
theorem norm_conv_le_self (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q p) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖conv hpq hp x y‖ ≤ ‖y‖ * ‖x‖ := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let g : ℤ → ℝ := fun k ↦ ∑' n : ℤ, |y n| * |x (k - n)|
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k ↦ tsum_nonneg fun _ ↦ by positivity
  have hF_norm : ∀ F : Finset ℤ, ‖convAbsPartial hpq hp x y F‖ ≤ ‖y‖ * ‖x‖ := fun F ↦ by
    have hsum : ‖convAbsPartial hpq hp x y F‖ ≤ (∑ n ∈ F, |y n|) * ‖x‖ := by
      calc ‖∑ n ∈ F, |y n| • shift hpq hp n (absBM x)‖
          ≤ ∑ n ∈ F, ‖|y n| • shift hpq hp n (absBM x)‖ := norm_sum_le _ _
        _ = ∑ n ∈ F, |y n| * ‖absBM x‖ := Finset.sum_congr rfl fun n _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_abs, norm_shift_self hpq hp n (absBM x)]
        _ = (∑ n ∈ F, |y n|) * ‖absBM x‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ n ∈ F, |y n|) * ‖x‖ := mul_le_mul_of_nonneg_left
            (norm_le_of_abs_le fun l ↦ by change |(|x l|)| ≤ |x l|; rw [abs_abs])
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    rw [norm_lpOne_eq_tsum_abs]
    exact (summable_abs_lpOne y).sum_le_tsum F fun _ _ ↦ abs_nonneg _
  refine norm_le_of_forall_finset_sum_le hp hp (mul_nonneg (norm_nonneg y) (norm_nonneg x))
    fun s ↦ ?_
  let t : (ℤ → ℝ) → ℕ × ℤ → ℝ := fun z jk ↦
    ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
      (∑ l ∈ dyadicInterval jk.1 jk.2, |z l| ^ p.toReal) ^ (p.toReal / p.toReal)
  have hconv_le_g : ∑ jk ∈ s, t (conv hpq hp x y) jk ≤ ∑ jk ∈ s, t g jk := by
    refine Finset.sum_le_sum fun jk _ ↦ mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_le_sum fun l _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ ENNReal.toReal_nonneg)
      (div_nonneg hp_pos.le hp_pos.le)
    rw [abs_of_nonneg (hg_nn l), coe_conv]
    exact abs_seqConv_le_tsum_abs x y l
  refine hconv_le_g.trans ?_
  have hF_le : ∀ F : Finset ℤ,
      ∑ jk ∈ s, t (convAbsPartial hpq hp x y F) jk ≤ (‖y‖ * ‖x‖) ^ p.toReal := fun F ↦ by
    have hsumF := (memBourgainMorrey_iff_summable hp hp).mp (convAbsPartial hpq hp x y F).mem
    have hpart : ∑ jk ∈ s, t (convAbsPartial hpq hp x y F) jk ≤
        ‖convAbsPartial hpq hp x y F‖ ^ p.toReal := by
      rw [norm_rpow_eq_tsum hp hp]
      exact hsumF.sum_le_tsum s fun jk _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    exact hpart.trans (Real.rpow_le_rpow (norm_nonneg _) (hF_norm F) hp_pos.le)
  have htend : Tendsto (fun F : Finset ℤ ↦ ∑ jk ∈ s, t (convAbsPartial hpq hp x y F) jk)
      atTop (𝓝 (∑ jk ∈ s, t g jk)) :=
    tendsto_finset_sum_real s fun jk _ ↦
      tendsto_weighted_abs_rpow (p := p) (tendsto_convAbsPartial hpq hp x y) _
        (div_nonneg hp_pos.le hp_pos.le) (dyadicInterval jk.1 jk.2)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hF_le)

/-! ### Section 4: Algebraic & $\ell^1(\mathbb{Z})$-module laws for `BourgainMorreySeq.conv` -/

/-- Left additivity of `BourgainMorreySeq.conv`. -/
theorem conv_add_left (hpq : p ≤ q) (hp : p ≠ ∞)
    (x₁ x₂ : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp (x₁ + x₂) y = conv hpq hp x₁ y + conv hpq hp x₂ y := by
  ext k
  simp only [toFun_eq_coe, conv_apply, add_apply, add_mul]
  exact (summable_conv_bm x₁ y k).tsum_add (summable_conv_bm x₂ y k)

/-- Right additivity of `BourgainMorreySeq.conv`. -/
theorem conv_add_right (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y₁ y₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp x (y₁ + y₂) = conv hpq hp x y₁ + conv hpq hp x y₂ := by
  ext k
  simp only [toFun_eq_coe, conv_apply, add_apply, lp.coeFn_add, Pi.add_apply, mul_add]
  exact (summable_conv_bm x y₁ k).tsum_add (summable_conv_bm x y₂ k)

/-- Left scalar homogeneity of `BourgainMorreySeq.conv`. -/
theorem conv_smul_left (hpq : p ≤ q) (hp : p ≠ ∞)
    (c : ℝ) (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp (c • x) y = c • conv hpq hp x y := by
  ext k
  simp only [toFun_eq_coe, conv_apply, smul_apply, mul_assoc, tsum_mul_left]

/-- Right scalar homogeneity of `BourgainMorreySeq.conv`. -/
theorem conv_smul_right (hpq : p ≤ q) (hp : p ≠ ∞)
    (c : ℝ) (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp x (c • y) = c • conv hpq hp x y := by
  ext k
  simp only [toFun_eq_coe, conv_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_left_comm, tsum_mul_left]

/-- Left zero law for `BourgainMorreySeq.conv`. -/
@[simp]
theorem conv_zero_left (hpq : p ≤ q) (hp : p ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv (p := p) (q := q) (r := r) hpq hp 0 y = 0 := by
  ext k; simp [toFun_eq_coe, conv_apply]

/-- Right zero law for `BourgainMorreySeq.conv`. -/
@[simp]
theorem conv_zero_right (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    conv hpq hp x 0 = 0 := by
  ext k; simp [toFun_eq_coe, conv_apply]

/-- Left negation law for `BourgainMorreySeq.conv`. -/
@[simp]
theorem conv_neg_left (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp (-x) y = -conv hpq hp x y := by
  simpa only [neg_one_smul] using conv_smul_left hpq hp (-1) x y

/-- Right negation law for `BourgainMorreySeq.conv`. -/
@[simp]
theorem conv_neg_right (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp x (-y) = -conv hpq hp x y := by
  simpa only [neg_one_smul] using conv_smul_right hpq hp (-1) x y

/-- Left subtraction law for `BourgainMorreySeq.conv`. -/
theorem conv_sub_left (hpq : p ≤ q) (hp : p ≠ ∞)
    (x₁ x₂ : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp (x₁ - x₂) y = conv hpq hp x₁ y - conv hpq hp x₂ y := by
  rw [sub_eq_add_neg, conv_add_left, conv_neg_left, ← sub_eq_add_neg]

/-- Right subtraction law for `BourgainMorreySeq.conv`. -/
theorem conv_sub_right (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y₁ y₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp x (y₁ - y₂) = conv hpq hp x y₁ - conv hpq hp x y₂ := by
  rw [sub_eq_add_neg, conv_add_right, conv_neg_right, ← sub_eq_add_neg]

/-- Convolving $x \in \ell^p_{q, r}(\mathbb{Z})$ with the unit point mass $\delta_n$ shifts $x$
by $n$. -/
theorem conv_single (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) (n : ℤ) :
    conv hpq hp x (lp.single 1 n 1) = shift hpq hp n x := by
  ext k
  simp only [toFun_eq_coe, conv_apply, shift_apply]
  refine (tsum_eq_single n fun m hm ↦ ?_).trans (by simp [lp.single_apply])
  simp [lp.single_apply, hm]

/-- Convolving $x \in \ell^p_{q, r}(\mathbb{Z})$ with the identity kernel $\delta_0$ fixes $x$. -/
@[simp]
theorem conv_single_zero (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    conv hpq hp x (lp.single 1 0 1) = x := by
  rw [conv_single, shift_zero]

/-- Associativity of the $\ell^1(\mathbb{Z})$-module action on `BourgainMorreySeq p q r`:
$(x * y) * z = x * (y * z)$. -/
theorem conv_assoc (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (y z : lp (fun _ : ℤ ↦ ℝ) 1) :
    conv hpq hp (conv hpq hp x y) z = conv hpq hp x (lpOneConv y z) := by
  ext k
  simp only [toFun_eq_coe, coe_conv]
  exact congr_fun (seqConv_assoc_of_bounded (norm_apply_le_norm x) y z) k

/-! ### Section 5: Continuous convolution operators `BourgainMorreySeq.convCLM` -/

/-- Bounded convolution operator $T_y(x) = x * y$ on `BourgainMorreySeq p q r` for an
$\ell^1(\mathbb{Z})$ kernel $y$ (Section 7). -/
def convCLM (hpq : p ≤ q) (hp : p ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ conv hpq hp x y
      map_add' := fun x₁ x₂ ↦ conv_add_left hpq hp x₁ x₂ y
      map_smul' := fun c x ↦ conv_smul_left hpq hp c x y }
    (25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
      (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖y‖)
    (fun x ↦ norm_conv_le hpq hp x y)

/-- Evaluation formula for `BourgainMorreySeq.convCLM`. -/
@[simp, grind =]
theorem convCLM_apply (hpq : p ≤ q) (hp : p ≠ ∞)
    (y : lp (fun _ : ℤ ↦ ℝ) 1) (x : BourgainMorreySeq p q r) :
    convCLM hpq hp y x = conv hpq hp x y := by
  simp only [convCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Convolution by the point mass $\delta_n$ equals the shift operator $T_n$. -/
theorem convCLM_single (hpq : p ≤ q) (hp : p ≠ ∞) (n : ℤ) :
    convCLM (p := p) (q := q) (r := r) hpq hp (lp.single 1 n 1) = shift hpq hp n := by
  ext x k; simp [toFun_eq_coe, conv_single]

/-- Convolution by $\delta_0$ is the identity operator. -/
@[simp]
theorem convCLM_single_zero (hpq : p ≤ q) (hp : p ≠ ∞) :
    convCLM (p := p) (q := q) (r := r) hpq hp (lp.single 1 0 1) =
      ContinuousLinearMap.id ℝ (BourgainMorreySeq p q r) := by
  ext x k; simp [toFun_eq_coe]

/-- Multiplicativity of $y \mapsto T_y$: $T_{y * z} = T_y \circ T_z$. -/
theorem convCLM_lpOneConv (hpq : p ≤ q) (hp : p ≠ ∞) (y z : lp (fun _ : ℤ ↦ ℝ) 1) :
    convCLM (p := p) (q := q) (r := r) hpq hp (lpOneConv y z) =
      (convCLM hpq hp y).comp (convCLM hpq hp z) := by
  ext x k
  simp only [toFun_eq_coe, ContinuousLinearMap.comp_apply, convCLM_apply, conv_assoc,
    lpOneConv_comm z y]

/-- Commutativity of convolution operators: $T_y \circ T_z = T_z \circ T_y$. -/
theorem convCLM_comm (hpq : p ≤ q) (hp : p ≠ ∞) (y z : lp (fun _ : ℤ ↦ ℝ) 1) :
    (convCLM (p := p) (q := q) (r := r) hpq hp y).comp (convCLM hpq hp z) =
      (convCLM hpq hp z).comp (convCLM hpq hp y) := by
  rw [← convCLM_lpOneConv, lpOneConv_comm, convCLM_lpOneConv]

/-- Additivity of $y \mapsto T_y$. -/
theorem convCLM_add (hpq : p ≤ q) (hp : p ≠ ∞) (y₁ y₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    convCLM (p := p) (q := q) (r := r) hpq hp (y₁ + y₂) =
      convCLM hpq hp y₁ + convCLM hpq hp y₂ := by
  ext x k; simp [toFun_eq_coe, conv_add_right]

/-- Subtractivity of $y \mapsto T_y$. -/
theorem convCLM_sub (hpq : p ≤ q) (hp : p ≠ ∞) (y₁ y₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    convCLM (p := p) (q := q) (r := r) hpq hp (y₁ - y₂) =
      convCLM hpq hp y₁ - convCLM hpq hp y₂ := by
  ext x k; simp [toFun_eq_coe, conv_sub_right]

/-- Scalar homogeneity of $y \mapsto T_y$. -/
theorem convCLM_smul (hpq : p ≤ q) (hp : p ≠ ∞) (c : ℝ) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    convCLM (p := p) (q := q) (r := r) hpq hp (c • y) = c • convCLM hpq hp y := by
  ext x k; simp [toFun_eq_coe, conv_smul_right]

/-- Zero kernel induces the zero convolution operator. -/
@[simp]
theorem convCLM_zero (hpq : p ≤ q) (hp : p ≠ ∞) :
    convCLM (p := p) (q := q) (r := r) hpq hp 0 = 0 := by
  ext x k; simp [toFun_eq_coe]

/-- Negation law for $y \mapsto T_y$. -/
@[simp]
theorem convCLM_neg (hpq : p ≤ q) (hp : p ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    convCLM (p := p) (q := q) (r := r) hpq hp (-y) = -convCLM hpq hp y := by
  ext x k; simp [toFun_eq_coe]

/-- Operator norm bound for `BourgainMorreySeq.convCLM` under the dyadic norm. -/
theorem norm_convCLM_le (hpq : p ≤ q) (hp : p ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖convCLM (p := p) (q := q) (r := r) hpq hp y‖ ≤
      25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖y‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Exact operator norm bound `‖convCLM hpq hp y‖ ≤ ‖y‖` under the dyadic norm when $r = p$. -/
theorem norm_convCLM_le_self (hpq : p ≤ q) (hp : p ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖convCLM (p := p) (q := q) (r := p) hpq hp y‖ ≤ ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun x ↦
    norm_conv_le_self hpq hp x y

end BourgainMorreySeq

/-- Constant-$1$ bound for `BourgainMorreySeq.convCLM` under `centeredNorm`. -/
theorem centeredNorm_convCLM_apply_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (y : lp (fun _ : ℤ ↦ ℝ) 1) (x : BourgainMorreySeq p q r) :
    centeredNorm p q r (BourgainMorreySeq.convCLM hpq hp y x) ≤ ‖y‖ * centeredNorm p q r x :=
  centeredNorm_conv_le hpq hp x y

/-- Constant-$1$ bound for `BourgainMorreySeq.convCLM` under `dyadicLengthNorm`. -/
theorem dyadicLengthNorm_convCLM_apply_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (y : lp (fun _ : ℤ ↦ ℝ) 1) (x : BourgainMorreySeq p q r) :
    dyadicLengthNorm p q r (BourgainMorreySeq.convCLM hpq hp y x) ≤
      ‖y‖ * dyadicLengthNorm p q r x :=
  dyadicLengthNorm_conv_le hpq hp x y

end BourgainMorreyConv

/-! ### Section 6: Counterexample to constant-$1$ dyadic convolution inequality when $r \ne p$ -/

/-- Counterexample on genuine interior parameters ($p = 1$, $q = 2$, $r = 2$, so
$1 \le p < q < \infty$, $1 \le r < \infty$, $r \ne p$) showing that the dyadic norm does not
satisfy $\|x * y\| \le \|y\|_{\ell^1} \|x\|$ in general when $r \ne p$ (taking
$x = e^{-1} + e^0$ and $y = \delta_1$, where $\|x\| = 2$, $\|y\|_{\ell^1} = 1$, and
$\|x * y\|^2 \ge 5 > 4$). -/
theorem exists_dyadic_norm_conv_gt_mul :
    ∃ (p q r : ℝ≥0∞) (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ r))
      (hpq : p < q) (hq : q ≠ ∞) (_ : r ≠ ∞), r ≠ p ∧
      ∃ (x : BourgainMorreySeq p q r) (y : lp (fun _ : ℤ ↦ ℝ) 1),
        ‖y‖ * ‖x‖ < ‖BourgainMorreySeq.conv hpq.le (hpq.trans hq.lt_top).ne x y‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hpq : (1 : ℝ≥0∞) < 2 := by norm_num
  have hq : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hr : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hp : (1 : ℝ≥0∞) ≠ ∞ := (hpq.trans hq.lt_top).ne
  let x : BourgainMorreySeq 1 2 2 :=
    BourgainMorreySeq.unitVec hpq (-1) + BourgainMorreySeq.unitVec hpq 0
  let y : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 1 1
  refine ⟨1, 2, 2, inferInstance, inferInstance, hpq, hq, hr, by norm_num, x, y, ?_⟩
  let z : BourgainMorreySeq 1 2 2 := BourgainMorreySeq.conv hpq.le hp x y
  have hy_norm : ‖y‖ = 1 := by simp only [y]; rw [lp.norm_single zero_lt_one, norm_one]
  have hx_val : ∀ l : ℤ, |x l| = if l = -1 ∨ l = 0 then 1 else 0 := fun l ↦ by
    change |BourgainMorreySeq.unitVec hpq (-1) l + BourgainMorreySeq.unitVec hpq 0 l| = _
    simp only [BourgainMorreySeq.unitVec_apply]; split_ifs <;> norm_num <;> omega
  have hz_val : ∀ l : ℤ, |z l| = if l = 0 ∨ l = 1 then 1 else 0 := fun l ↦ by
    rw [show z = BourgainMorreySeq.shift hpq.le hp 1 x from BourgainMorreySeq.conv_single _ _ x 1,
      BourgainMorreySeq.shift_apply, hx_val (l - 1)]
    split_ifs <;> norm_num <;> omega
  have hterm : ∀ (w : BourgainMorreySeq 1 2 2) (j : ℕ) (k : ℤ),
      ((dyadicInterval j k).card : ℝ) ^
        ((2 : ℝ≥0∞).toReal * ((2 : ℝ≥0∞)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal)) *
        (∑ l ∈ dyadicInterval j k, |w l| ^ (1 : ℝ≥0∞).toReal) ^
          ((2 : ℝ≥0∞).toReal / (1 : ℝ≥0∞).toReal) =
        ((2 : ℝ)⁻¹) ^ j * (∑ l ∈ dyadicInterval j k, |w l|) ^ (2 : ℕ) := fun w j k ↦ by
    simp only [card_dyadicInterval, Nat.cast_pow, Nat.cast_two, ENNReal.toReal_ofNat,
      ENNReal.toReal_one, ENNReal.toReal_inv, inv_one, Real.rpow_one, div_one]
    rw [show (2 : ℝ) * ((2 : ℝ)⁻¹ - 1) = -1 by norm_num, Real.rpow_neg_one, inv_pow,
      Real.rpow_two]
  have hx_sq : ‖x‖ ^ (2 : ℝ) = 4 := by
    have h1 := BourgainMorreySeq.norm_rpow_eq_tsum hp hr x
    have hsum_all := (memBourgainMorrey_iff_summable hp hr).mp x.mem
    rw [hsum_all.tsum_prod' fun j ↦ hsum_all.prod_factor j] at h1
    have hrow : ∀ j : ℕ,
        (∑' k : ℤ, ((2 : ℝ)⁻¹) ^ j * (∑ l ∈ dyadicInterval j k, |x l|) ^ (2 : ℕ)) =
          2 * ((2 : ℝ)⁻¹) ^ j := fun j ↦ by
      have h2j : (1 : ℤ) ≤ (2 : ℤ) ^ j := by exact_mod_cast Nat.one_le_two_pow
      have hm1_mem : (-1 : ℤ) ∈ dyadicInterval j (-1) := by rw [mem_dyadicInterval]; omega
      have h0_mem : (0 : ℤ) ∈ dyadicInterval j 0 := by rw [mem_dyadicInterval]; omega
      have hsum_k : ∀ k : ℤ, ∑ l ∈ dyadicInterval j k, |x l| =
          if k = -1 ∨ k = 0 then 1 else 0 := fun k ↦ by
        by_cases hk1 : k = -1
        · subst hk1
          have h0_nmem : (0 : ℤ) ∉ dyadicInterval j (-1) := by rw [mem_dyadicInterval]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h, Finset.sum_eq_single (-1)
            (fun l hl hne ↦ by
              rw [hx_val l]; split_ifs with h
              · rcases h with rfl | rfl
                · exact absurd rfl hne
                · exact absurd hl h0_nmem
              · rfl)
            (fun h ↦ absurd hm1_mem h), hx_val]
          simp
        · by_cases hk0 : k = 0
          · subst hk0
            have hm1_nmem : (-1 : ℤ) ∉ dyadicInterval j 0 := by rw [mem_dyadicInterval]; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, Finset.sum_eq_single 0
              (fun l hl hne ↦ by
                rw [hx_val l]; split_ifs with h
                · rcases h with rfl | rfl
                  · exact absurd hl hm1_nmem
                  · exact absurd rfl hne
                · rfl)
              (fun h ↦ absurd h0_mem h), hx_val]
            simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rintro (rfl | rfl) <;> contradiction)]
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            rw [hx_val l]; split_ifs with h
            · rcases h with rfl | rfl
              · exact absurd ((mem_dyadicInterval_iff_dyadicIndex.mp hl).symm.trans
                  (mem_dyadicInterval_iff_dyadicIndex.mp hm1_mem)) hk1
              · exact absurd ((mem_dyadicInterval_iff_dyadicIndex.mp hl).symm.trans
                  (mem_dyadicInterval_iff_dyadicIndex.mp h0_mem)) hk0
            · rfl
      have htsum_pair : (∑' k : ℤ, (∑ l ∈ dyadicInterval j k, |x l|) ^ (2 : ℕ)) = 2 := by
        have hsupp : ∀ k : ℤ, k ∉ ({(-1 : ℤ), 0} : Finset ℤ) →
            (∑ l ∈ dyadicInterval j k, |x l|) ^ (2 : ℕ) = 0 := fun k hk ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hk
          rw [hsum_k k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; norm_num
        rw [tsum_eq_sum hsupp, Finset.sum_pair (by norm_num), hsum_k (-1), hsum_k 0]
        norm_num
      rw [tsum_mul_left, htsum_pair, mul_comm]
    have h1' : ‖x‖ ^ (2 : ℝ) = ∑' j : ℕ, 2 * ((2 : ℝ)⁻¹) ^ j := by
      have h1_lhs : ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by simp
      rw [h1_lhs, h1]
      refine tsum_congr fun j ↦ ?_
      rw [← hrow j]
      exact tsum_congr fun k ↦ hterm x j k
    rw [h1', tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hz_sq : (5 : ℝ) ≤ ‖z‖ ^ (2 : ℝ) := by
    let S : Finset (ℕ × ℤ) := {(0, 0), (0, 1), (1, 0), (2, 0)}
    have hsum_z := (memBourgainMorrey_iff_summable hp hr).mp z.mem
    have hpart : ∑ jk ∈ S, ((2 : ℝ)⁻¹) ^ jk.1 * (∑ l ∈ dyadicInterval jk.1 jk.2, |z l|) ^ (2 : ℕ) ≤
        ‖z‖ ^ (2 : ℝ) := by
      have hnr := BourgainMorreySeq.norm_rpow_eq_tsum hp hr z
      simp only [ENNReal.toReal_ofNat] at hnr
      rw [hnr, ← Finset.sum_congr rfl fun jk _ ↦ hterm z jk.1 jk.2]
      exact hsum_z.sum_le_tsum S fun jk _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hI10 : dyadicInterval 1 0 = {0, 1} := by
      ext l; simp only [mem_dyadicInterval, pow_one, mul_zero, zero_add,
        Finset.mem_insert, Finset.mem_singleton]; omega
    have hI20 : dyadicInterval 2 0 = {0, 1, 2, 3} := by
      ext l; simp only [mem_dyadicInterval, mul_zero, zero_add,
        Finset.mem_insert, Finset.mem_singleton]; omega
    have hS_val :
        ∑ jk ∈ S, ((2 : ℝ)⁻¹) ^ jk.1 * (∑ l ∈ dyadicInterval jk.1 jk.2, |z l|) ^ (2 : ℕ) = 5 := by
      simp only [S]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [dyadicInterval_zero, hI10, hI20, Finset.sum_singleton,
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
        Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
        Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), hz_val]
      norm_num
    linarith
  have hsq_lt : (‖y‖ * ‖x‖) ^ (2 : ℝ) < ‖z‖ ^ (2 : ℝ) := by
    rw [hy_norm, one_mul, hx_sq]; linarith
  exact (Real.rpow_lt_rpow_iff (mul_nonneg (norm_nonneg y) (norm_nonneg x)) (norm_nonneg z)
    (by norm_num : (0 : ℝ) < 2)).mp hsq_lt

end Papers.arxiv_2602_00322
