module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kąkol, "Normal sequences without
   strongly normal subsequences", arXiv:2609.17432, https://arxiv.org/abs/2609.17432. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Topology.Algebra.Monoid

/-!
# The Weak-$\ell_2$ Marcinkiewicz Sequence Space

Formalization of the Banach sequence space $X$ and its coordinate functionals $(\delta_n)$ from
Section 4 (, Proposition 4.1 ) of Kąkol,
*Normal sequences without strongly normal subsequences* (`arXiv:2609.17432`):

1. **The weak-$\ell_2$ Marcinkiewicz Banach space $X$**: sequences $x \in \mathbb{K}^{\mathbb{N}}$
   with finite norm
   $$\|x\|_X = \sup_{\substack{F \subseteq \mathbb{N}\text{ finite}\\F \neq \varnothing}}
     \frac{1}{\sqrt{|F|}} \sum_{n \in F} |x_n| < \infty,$$
   equipped with its Banach space structure (`NormedAddCommGroup`, `NormedSpace 𝕜`,
   `CompleteSpace`).
2. **Coordinate functionals $(\delta_n)$ in $X^*$**: each $\delta_n$ has operator norm $1$
   (attained at the canonical unit vector $e_n$), and every unit-scalar linear combination
   $\sum_{j=1}^m \varepsilon_j \delta_{n_j}$ ($n_j$ distinct, $|\varepsilon_j| \le 1$) has norm at
   most $\sqrt{m}$.

## Main declarations

- `Papers.arxiv_2609_17432.WeakL2Space`: the weak-$\ell_2$ Marcinkiewicz sequence space $X$.
- `Papers.arxiv_2609_17432.WeakL2Space.norm_def`: definitional supremum formula for the norm
  on $X$.
- `Papers.arxiv_2609_17432.WeakL2Space.single`: canonical unit vectors $e_n$ in $X$.
- `Papers.arxiv_2609_17432.WeakL2Space.coordFunctional`: coordinate functionals
  $\delta_n \in X^*$.
- `Papers.arxiv_2609_17432.WeakL2Space.norm_coordFunctional`: $\|\delta_n\|_{X^*} = 1$.
- `Papers.arxiv_2609_17432.WeakL2Space.norm_sum_smul_coordFunctional_le`: the $\sqrt{m}$ bound
  for finite unit-scalar linear combinations of distinct coordinate functionals.

## Source correspondence

- `Kakol_normal_sequences_revised.tex` (Section 4, lines 393–415,
  Proposition 4.1; `arXiv:2609.17432`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Filter Topology
open scoped ENNReal

section FinsetAvg

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def finsetAvg (x : ℕ → 𝕜) (F : {F : Finset ℕ // F.Nonempty}) : ℝ :=
  (∑ n ∈ F.1, ‖x n‖) / Real.sqrt F.1.card

private lemma finsetAvg_nonneg (x : ℕ → 𝕜) (F : {F : Finset ℕ // F.Nonempty}) :
    0 ≤ finsetAvg x F :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)

private lemma finsetAvg_zero (F : {F : Finset ℕ // F.Nonempty}) :
    finsetAvg (0 : ℕ → 𝕜) F = 0 := by
  simp [finsetAvg]

private lemma finsetAvg_neg (x : ℕ → 𝕜) (F : {F : Finset ℕ // F.Nonempty}) :
    finsetAvg (-x) F = finsetAvg x F := by
  simp [finsetAvg]

private lemma finsetAvg_add_le (x y : ℕ → 𝕜) (F : {F : Finset ℕ // F.Nonempty}) :
    finsetAvg (x + y) F ≤ finsetAvg x F + finsetAvg y F := by
  unfold finsetAvg
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦ norm_add_le (x n) (y n)

private lemma finsetAvg_smul (c : 𝕜) (x : ℕ → 𝕜) (F : {F : Finset ℕ // F.Nonempty}) :
    finsetAvg (c • x) F = ‖c‖ * finsetAvg x F := by
  unfold finsetAvg
  have hsum : ∑ n ∈ F.1, ‖(c • x) n‖ = ‖c‖ * ∑ n ∈ F.1, ‖x n‖ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
  rw [hsum, mul_div_assoc]

end FinsetAvg

private instance : Nonempty {F : Finset ℕ // F.Nonempty} :=
  ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩

/-- The **weak-$\ell_2$ Marcinkiewicz sequence space** $X$ over $\mathbb{K}$, consisting of all
sequences $x \in \mathbb{K}^{\mathbb{N}}$ such that
$$\|x\|_X = \sup_{\substack{F \subseteq \mathbb{N}\text{ finite}\\F \neq \varnothing}}
  \frac{1}{\sqrt{|F|}} \sum_{n \in F} |x_n| < \infty.$$ -/
@[ext]
structure WeakL2Space (𝕜 : Type*) [RCLike 𝕜] where
  /-- The underlying coordinate sequence in `ℕ → 𝕜`. -/
  val : ℕ → 𝕜
  /-- Boundedness of normalized finite partial sums over nonempty finite subsets of `ℕ`. -/
  bddAbove : BddAbove
    (Set.range fun F : {F : Finset ℕ // F.Nonempty} ↦
      (∑ n ∈ F.1, ‖val n‖) / Real.sqrt F.1.card)

namespace WeakL2Space

section Instances

variable {𝕜 : Type*} [RCLike 𝕜]

noncomputable instance : Zero (WeakL2Space 𝕜) where
  zero :=
    { val := 0
      bddAbove := ⟨0, by rintro _ ⟨F, rfl⟩; exact (finsetAvg_zero (𝕜 := 𝕜) F).le⟩ }

noncomputable instance : Add (WeakL2Space 𝕜) where
  add x y :=
    { val := x.val + y.val
      bddAbove := by
        obtain ⟨Cx, hCx⟩ := x.bddAbove
        obtain ⟨Cy, hCy⟩ := y.bddAbove
        refine ⟨Cx + Cy, ?_⟩
        rintro _ ⟨F, rfl⟩
        have hxF : finsetAvg x.val F ≤ Cx := hCx ⟨F, rfl⟩
        have hyF : finsetAvg y.val F ≤ Cy := hCy ⟨F, rfl⟩
        exact (finsetAvg_add_le x.val y.val F).trans (add_le_add hxF hyF) }

noncomputable instance : Neg (WeakL2Space 𝕜) where
  neg x :=
    { val := -x.val
      bddAbove := by
        obtain ⟨Cx, hCx⟩ := x.bddAbove
        refine ⟨Cx, ?_⟩
        rintro _ ⟨F, rfl⟩
        exact (finsetAvg_neg x.val F).le.trans (hCx ⟨F, rfl⟩) }

noncomputable instance : Sub (WeakL2Space 𝕜) where
  sub x y := x + -y

noncomputable instance : SMul 𝕜 (WeakL2Space 𝕜) where
  smul c x :=
    { val := c • x.val
      bddAbove := by
        obtain ⟨Cx, hCx⟩ := x.bddAbove
        refine ⟨‖c‖ * Cx, ?_⟩
        rintro _ ⟨F, rfl⟩
        have hxF : finsetAvg x.val F ≤ Cx := hCx ⟨F, rfl⟩
        calc
          finsetAvg (c • x.val) F = ‖c‖ * finsetAvg x.val F := finsetAvg_smul c x.val F
          _ ≤ ‖c‖ * Cx := mul_le_mul_of_nonneg_left hxF (norm_nonneg c) }

@[simp]
theorem val_zero (n : ℕ) : (0 : WeakL2Space 𝕜).val n = 0 :=
  rfl

@[simp]
theorem val_add (x y : WeakL2Space 𝕜) (n : ℕ) : (x + y).val n = x.val n + y.val n :=
  rfl

@[simp]
theorem val_neg (x : WeakL2Space 𝕜) (n : ℕ) : (-x).val n = -x.val n :=
  rfl

@[simp]
theorem val_sub (x y : WeakL2Space 𝕜) (n : ℕ) : (x - y).val n = x.val n - y.val n :=
  (sub_eq_add_neg (x.val n) (y.val n)).symm

@[simp]
theorem val_smul (c : 𝕜) (x : WeakL2Space 𝕜) (n : ℕ) : (c • x).val n = c * x.val n :=
  rfl

noncomputable instance : AddCommGroup (WeakL2Space 𝕜) where
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  neg_add_cancel a := by ext n; exact neg_add_cancel _
  add_comm a b := by ext n; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl
  nsmul k x := SMul.smul (k : 𝕜) x
  nsmul_zero x := by
    ext n
    change ((0 : ℕ) : 𝕜) * x.val n = 0
    simp
  nsmul_succ k x := by
    ext n
    change ((k + 1 : ℕ) : 𝕜) * x.val n = (k : 𝕜) * x.val n + x.val n
    push_cast
    ring
  zsmul k x := SMul.smul (k : 𝕜) x
  zsmul_zero' x := by
    ext n
    change ((0 : ℤ) : 𝕜) * x.val n = 0
    simp
  zsmul_succ' k x := by
    ext n
    change ((k.succ : ℤ) : 𝕜) * x.val n = ((k : ℤ) : 𝕜) * x.val n + x.val n
    push_cast
    ring
  zsmul_neg' k x := by
    ext n
    change ((Int.negSucc k : ℤ) : 𝕜) * x.val n = -(((k.succ : ℤ) : 𝕜) * x.val n)
    push_cast
    ring

noncomputable instance : Module 𝕜 (WeakL2Space 𝕜) where
  one_smul x := by ext n; exact one_mul _
  mul_smul c d x := by ext n; exact mul_assoc _ _ _
  smul_zero c := by ext n; exact mul_zero _
  smul_add c x y := by ext n; exact mul_add _ _ _
  add_smul c d x := by ext n; exact add_mul _ _ _
  zero_smul x := by ext n; exact zero_mul _

noncomputable instance : Norm (WeakL2Space 𝕜) where
  norm x := ⨆ F : {F : Finset ℕ // F.Nonempty},
    (∑ n ∈ F.1, ‖x.val n‖) / Real.sqrt F.1.card

/-- Definitional formula for the Marcinkiewicz norm on `WeakL2Space 𝕜`. -/
theorem norm_def (x : WeakL2Space 𝕜) :
    ‖x‖ = ⨆ F : {F : Finset ℕ // F.Nonempty},
      (∑ n ∈ F.1, ‖x.val n‖) / Real.sqrt F.1.card :=
  rfl

/-- Every nonempty finite partial average `(∑ n ∈ F, ‖x.val n‖) / √|F|` is bounded by `‖x‖`. -/
theorem finset_sum_le_norm (x : WeakL2Space 𝕜) (F : {F : Finset ℕ // F.Nonempty}) :
    (∑ n ∈ F.1, ‖x.val n‖) / Real.sqrt F.1.card ≤ ‖x‖ :=
  le_ciSup x.bddAbove F

/-- If every nonempty finite partial average of `x` is bounded above by `C`, then `‖x‖ ≤ C`. -/
theorem norm_le_of_forall_finset_sum_le (x : WeakL2Space 𝕜) {C : ℝ}
    (hC : ∀ F : Finset ℕ, F.Nonempty → (∑ n ∈ F, ‖x.val n‖) / Real.sqrt F.card ≤ C) :
    ‖x‖ ≤ C :=
  ciSup_le fun F ↦ hC F.1 F.2

/-- Each coordinate `‖x.val n‖` is bounded above by `‖x‖` (taking `F = {n}`). -/
theorem norm_apply_le (x : WeakL2Space 𝕜) (n : ℕ) : ‖x.val n‖ ≤ ‖x‖ := by
  have h := finset_sum_le_norm x ⟨{n}, Finset.singleton_nonempty n⟩
  simpa using h

private lemma norm_nonneg' (x : WeakL2Space 𝕜) : 0 ≤ ‖x‖ :=
  (finsetAvg_nonneg x.val ⟨{0}, Finset.singleton_nonempty 0⟩).trans
    (finset_sum_le_norm x ⟨{0}, Finset.singleton_nonempty 0⟩)

private lemma norm_smul_eq (c : 𝕜) (x : WeakL2Space 𝕜) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine norm_le_of_forall_finset_sum_le (c • x) fun F hF ↦ ?_
    change finsetAvg (c • x.val) ⟨F, hF⟩ ≤ ‖c‖ * ‖x‖
    rw [finsetAvg_smul]
    exact mul_le_mul_of_nonneg_left (finset_sum_le_norm x ⟨F, hF⟩) (norm_nonneg c)
  · by_cases hc : ‖c‖ = 0
    · simp [hc, norm_nonneg']
    · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
      rw [← le_div_iff₀' hcpos]
      refine norm_le_of_forall_finset_sum_le x fun F hF ↦ ?_
      rw [le_div_iff₀' hcpos]
      calc
        ‖c‖ * ((∑ n ∈ F, ‖x.val n‖) / Real.sqrt F.card)
            = finsetAvg (c • x.val) ⟨F, hF⟩ := (finsetAvg_smul c x.val ⟨F, hF⟩).symm
        _ ≤ ‖c • x‖ := finset_sum_le_norm (c • x) ⟨F, hF⟩

theorem normedSpaceCore : NormedSpace.Core 𝕜 (WeakL2Space 𝕜) where
  norm_nonneg := norm_nonneg'
  norm_eq_zero_iff {x} := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · ext n
      have hle : ‖x.val n‖ ≤ 0 := hx ▸ norm_apply_le x n
      exact norm_le_zero_iff.mp hle
    · subst hx
      refine le_antisymm ?_ (norm_nonneg' 0)
      exact norm_le_of_forall_finset_sum_le 0 fun F _ ↦ by simp
  norm_smul c x := norm_smul_eq c x
  norm_triangle x y := by
    refine norm_le_of_forall_finset_sum_le (x + y) fun F hF ↦ ?_
    exact (finsetAvg_add_le x.val y.val ⟨F, hF⟩).trans
      (add_le_add (finset_sum_le_norm x ⟨F, hF⟩) (finset_sum_le_norm y ⟨F, hF⟩))

noncomputable instance : NormedAddCommGroup (WeakL2Space 𝕜) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance : NormedSpace 𝕜 (WeakL2Space 𝕜) :=
  NormedSpace.ofCore normedSpaceCore

/-- **Completeness of the weak-$\ell_2$ Marcinkiewicz space**: every norm-Cauchy sequence in
`WeakL2Space 𝕜` converges coordinatewise, and passing to the limit in each finite-set estimate
proves norm convergence. -/
noncomputable instance : CompleteSpace (WeakL2Space 𝕜) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy : ∀ n : ℕ, CauchySeq (fun m ↦ (u m).val n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    calc
      dist ((u m).val n) ((u k).val n) = ‖(u m).val n - (u k).val n‖ := dist_eq_norm _ _
      _ = ‖(u m - u k).val n‖ := by rw [val_sub]
      _ ≤ ‖u m - u k‖ := norm_apply_le (u m - u k) n
      _ = dist (u m) (u k) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm k hk
  choose x₀ hx₀ using fun n ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy n)
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ F : Finset ℕ, F.Nonempty →
      (∑ n ∈ F, ‖(u m).val n - x₀ n‖) / Real.sqrt F.card ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm F hF ↦ ?_⟩
    have hlim : Tendsto (fun k ↦ (∑ n ∈ F, ‖(u m).val n - (u k).val n‖) / Real.sqrt F.card)
        atTop (𝓝 ((∑ n ∈ F, ‖(u m).val n - x₀ n‖) / Real.sqrt F.card)) := by
      refine Tendsto.div_const ?_ _
      classical
      clear hF
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((tendsto_const_nhds.sub (hx₀ a)).norm).add ih
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    calc
      (∑ n ∈ F, ‖(u m).val n - (u k).val n‖) / Real.sqrt F.card
          = (∑ n ∈ F, ‖(u m - u k).val n‖) / Real.sqrt F.card := by simp only [val_sub]
      _ ≤ ‖u m - u k‖ := finset_sum_le_norm (u m - u k) ⟨F, hF⟩
      _ = dist (u m) (u k) := (dist_eq_norm _ _).symm
      _ ≤ ε := (hN m hm k hk).le
  obtain ⟨N₁, hN₁⟩ := htail 1 zero_lt_one
  have hx₀_bdd : BddAbove
      (Set.range fun F : {F : Finset ℕ // F.Nonempty} ↦
        (∑ n ∈ F.1, ‖x₀ n‖) / Real.sqrt F.1.card) := by
    refine ⟨‖u N₁‖ + 1, ?_⟩
    rintro _ ⟨F, rfl⟩
    have htri : finsetAvg x₀ F ≤
        finsetAvg (u N₁).val F + finsetAvg ((u N₁).val - x₀) F := by
      unfold finsetAvg
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hsplit : x₀ n = (u N₁).val n + (x₀ n - (u N₁).val n) := by ring
      calc
        ‖x₀ n‖ = ‖(u N₁).val n + (x₀ n - (u N₁).val n)‖ := by conv_lhs => rw [hsplit]
        _ ≤ ‖(u N₁).val n‖ + ‖x₀ n - (u N₁).val n‖ := norm_add_le _ _
        _ = ‖(u N₁).val n‖ + ‖((u N₁).val - x₀) n‖ := by
          rw [norm_sub_rev]
          rfl
    calc
      (∑ n ∈ F.1, ‖x₀ n‖) / Real.sqrt F.1.card = finsetAvg x₀ F := rfl
      _ ≤ finsetAvg (u N₁).val F + finsetAvg ((u N₁).val - x₀) F := htri
      _ ≤ ‖u N₁‖ + 1 := add_le_add (finset_sum_le_norm (u N₁) F) (hN₁ N₁ le_rfl F.1 F.2)
  let x : WeakL2Space 𝕜 := ⟨x₀, hx₀_bdd⟩
  refine ⟨x, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u m - x‖ ≤ ε / 2 := by
    refine norm_le_of_forall_finset_sum_le (u m - x) fun F hF ↦ ?_
    simpa only [val_sub] using hN m hm F hF
  linarith

private lemma finsetAvg_pi_single_le (n : ℕ) (c : 𝕜) (F : {F : Finset ℕ // F.Nonempty}) :
    finsetAvg (Pi.single n c) F ≤ ‖c‖ := by
  unfold finsetAvg
  have hsum : ∑ k ∈ F.1, ‖(Pi.single n c : ℕ → 𝕜) k‖ ≤ ‖c‖ := by
    by_cases hn : n ∈ F.1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn
        simp [Pi.single_eq_of_ne hkn]
      · intro hnot
        exact False.elim (hnot hn)
    · have hzero : ∑ k ∈ F.1, ‖(Pi.single n c : ℕ → 𝕜) k‖ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
        simp [Pi.single_eq_of_ne hkn]
      rw [hzero]
      exact norm_nonneg c
  have hsqrt : 1 ≤ Real.sqrt F.1.card := by
    refine Real.one_le_sqrt.mpr ?_
    exact Nat.one_le_cast.mpr (Finset.Nonempty.card_pos F.2)
  calc
    (∑ k ∈ F.1, ‖(Pi.single n c : ℕ → 𝕜) k‖) / Real.sqrt F.1.card
        ≤ ‖c‖ / 1 := div_le_div₀ (norm_nonneg c) hsum zero_lt_one hsqrt
    _ = ‖c‖ := div_one _

end Instances

/-- The $n$-th canonical unit vector $e_n$ in `WeakL2Space 𝕜` scaled by `c : 𝕜`. -/
@[expose]
noncomputable def single (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (c : 𝕜) : WeakL2Space 𝕜 where
  val := Pi.single n c
  bddAbove := ⟨‖c‖, by rintro _ ⟨F, rfl⟩; exact finsetAvg_pi_single_le n c F⟩

/-- The $n$-th coordinate evaluation functional $\delta_n \in X^*$, sending `x ↦ x.val n`. -/
@[expose]
noncomputable def coordFunctional (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    StrongDual 𝕜 (WeakL2Space 𝕜) :=
  LinearMap.mkContinuous
    ({ toFun := fun x : WeakL2Space 𝕜 ↦ x.val n
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : WeakL2Space 𝕜 →ₗ[𝕜] 𝕜)
    1
    (fun x ↦ by simpa using norm_apply_le x n)

section UnitVectorsAndDual

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp]
theorem val_single (n : ℕ) (c : 𝕜) : (single 𝕜 n c).val = Pi.single n c :=
  rfl

/-- The norm of `WeakL2Space.single 𝕜 n c` equals `‖c‖`. -/
@[simp]
theorem norm_single (n : ℕ) (c : 𝕜) : ‖single 𝕜 n c‖ = ‖c‖ := by
  refine le_antisymm ?_ ?_
  · exact norm_le_of_forall_finset_sum_le (single 𝕜 n c) fun F hF ↦
      finsetAvg_pi_single_le n c ⟨F, hF⟩
  · have h := finset_sum_le_norm (single 𝕜 n c) ⟨{n}, Finset.singleton_nonempty n⟩
    simpa using h

@[simp]
theorem coordFunctional_apply (n : ℕ) (x : WeakL2Space 𝕜) :
    coordFunctional 𝕜 n x = x.val n :=
  rfl

/-- Each coordinate functional $\delta_n$ has operator norm $1$, attained at `single 𝕜 n 1`. -/
@[simp]
theorem norm_coordFunctional (n : ℕ) : ‖coordFunctional 𝕜 n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have h := ContinuousLinearMap.le_opNorm (coordFunctional 𝕜 n) (single 𝕜 n 1)
    simpa using h

/-- **Finite unit-scalar linear combination bound**: for any $m$ distinct indices $n_1, \dots, n_m$
and scalars $\varepsilon_j \in \mathbb{K}$ with $|\varepsilon_j| \le 1$,
$$\left\|\sum_{j=1}^m \varepsilon_j \delta_{n_j}\right\|_{X^*} \le \sqrt{m}.$$ -/
theorem norm_sum_smul_coordFunctional_le (m : ℕ) (n : Fin m → ℕ) (hn : Function.Injective n)
    (ε : Fin m → 𝕜) (hε : ∀ j : Fin m, ‖ε j‖ ≤ 1) :
    ‖∑ j : Fin m, ε j • coordFunctional 𝕜 (n j)‖ ≤ Real.sqrt m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg m) fun x ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let F : Finset ℕ := Finset.univ.image n
    have hF_ne : F.Nonempty := ⟨n ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hF_card : F.card = m := by
      rw [Finset.card_image_of_injective _ hn, Finset.card_fin]
    have hsqrt_ne : Real.sqrt F.card ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hF_card ▸ hm))
    calc
      ‖(∑ j : Fin m, ε j • coordFunctional 𝕜 (n j)) x‖
          = ‖∑ j : Fin m, ε j * x.val (n j)‖ := by simp [sum_apply]
      _ ≤ ∑ j : Fin m, ‖ε j * x.val (n j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖x.val (n j)‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hε j)
      _ = ∑ k ∈ F, ‖x.val k‖ :=
          (Finset.sum_image (f := fun k ↦ ‖x.val k‖) (fun a _ b _ hab ↦ hn hab)).symm
      _ = ((∑ k ∈ F, ‖x.val k‖) / Real.sqrt F.card) * Real.sqrt F.card :=
          (div_mul_cancel₀ _ hsqrt_ne).symm
      _ ≤ ‖x‖ * Real.sqrt F.card :=
          mul_le_mul_of_nonneg_right (finset_sum_le_norm x ⟨F, hF_ne⟩) (Real.sqrt_nonneg _)
      _ = Real.sqrt m * ‖x‖ := by rw [hF_card, mul_comm]

end UnitVectorsAndDual

end WeakL2Space

end Papers.arxiv_2609_17432

end
