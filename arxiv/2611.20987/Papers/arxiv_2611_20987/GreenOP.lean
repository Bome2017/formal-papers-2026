module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import Papers.arxiv_2611_20987.MonoidOP

/-!
# Regularity, Green's Relations, and Rank Coding of $\mathrm{OP}_n$

Formalization of the first half of Section 3 (`lines 518–613`) of P. M. Catarino and
P. M. Higgins, *The Monoid of Orientation-preserving Mappings on a Chain*
(`main.tex`, `arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.isRegular_orientationPreservingMonoid`,
  `isRegularSubsemigroup_orientationPreservingMonoid`: von Neumann regularity
  of $\mathrm{OP}_n$.
- `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenLLE_iff_range_subset`,
  `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenRLE_iff_ker_le`,
  `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenR_iff_ker_eq`,
  `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenL_iff_range_eq`,
  `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenH_iff`,
  `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenD_eq_greenJ`: Green's relations on
  $\mathrm{OP}_n$.
- `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenL_iff_orderPreservingMonoid`,
  `Papers.arxiv_2611_20987.exists_orderPreserving_greenR_and_not_orientationPreserving_greenR`,
  `Papers.arxiv_2611_20987.exists_orientationPreserving_greenR_and_not_orderPreserving_greenR`:
  comparison of $\mathcal{L}$- and $\mathcal{R}$-classes between $\mathrm{OP}_n$ and $O_n$.
- `Papers.arxiv_2611_20987.kernelInitialPoints`, `Papers.arxiv_2611_20987.rankIndex`,
  `Papers.arxiv_2611_20987.rankTripleToOP`, `Papers.arxiv_2611_20987.rankTriplesEquivOP`,
  `Papers.arxiv_2611_20987.greenHClass_rankTripleToOP`,
  `Papers.arxiv_2611_20987.natCard_greenHClass_of_two_le`: coding of rank-$t$ elements and
  $\mathcal{H}$-classes for $t \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 3 (`lines 521–532`, Theorem 3.1):
    `Papers.arxiv_2611_20987.isRegular_orientationPreservingMonoid`,
    `Papers.arxiv_2611_20987.isRegularSubsemigroup_orientationPreservingMonoid`.
  - Section 3 (`lines 534–543`, Remark):
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenR_iff_ker_eq`,
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenL_iff_range_eq`,
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenH_iff`,
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenD_eq_greenJ`.
  - Section 3 (`lines 549–563`, Lemma 3.2 and $\mathcal{R}$-counterexamples):
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenL_iff_orderPreservingMonoid`,
    `Papers.arxiv_2611_20987.exists_orderPreserving_greenR_and_not_orientationPreserving_greenR`,
    `Papers.arxiv_2611_20987.exists_orientationPreserving_greenR_and_not_orderPreserving_greenR`.
  - Section 3 (`lines 565–613`, `\label{thm:3.3}`):
    `Papers.arxiv_2611_20987.kernelInitialPoints`, `Papers.arxiv_2611_20987.rankTripleToOP`,
    `Papers.arxiv_2611_20987.rankTriplesEquivOP`,
    `Papers.arxiv_2611_20987.greenHClass_rankTripleToOP`,
    `Papers.arxiv_2611_20987.natCard_greenHClass_of_two_le`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

open Semigroup hiding IsRegular

section RegularityAndGreenRelations

private lemma finite_orientationPreservingMonoid (n : ℕ) :
    Finite (orientationPreservingMonoid n) :=
  Finite.of_injective (fun α (x : Fin n) ↦ α.1.unop x) fun _ _ h ↦
    Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))

private lemma finite_orderPreservingMonoid (n : ℕ) :
    Finite (orderPreservingMonoid n) :=
  Finite.of_injective (fun f (x : Fin n) ↦ f.1.unop x) fun _ _ h ↦
    Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))

/-- The monoid $\mathrm{OP}_n$ of orientation-preserving transformations on `Fin n` is
von Neumann regular. -/
theorem isRegular_orientationPreservingMonoid (n : ℕ) :
    Semigroup.IsRegular (orientationPreservingMonoid n) := by
  intro α
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨α, Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ x.elim0))⟩
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨k, hk, f, hf, hα⟩ := exists_cyclicShift_pow_mul_mem_orderPreservingMonoid α.2
    obtain ⟨f', hf'⟩ := isRegular_orderPreservingMonoid n ⟨f, hf⟩
    have hf'eq : f * f'.1 * f = f := congrArg Subtype.val hf'
    have hβ_mem : f'.1 * cyclicShift n ^ (n - k) ∈ orientationPreservingMonoid n :=
      (orientationPreservingMonoid n).mul_mem
        (orderPreservingMonoid_le_orientationPreservingMonoid n f'.2)
        ((orientationPreservingMonoid n).pow_mem (cyclicShift_mem_orientationPreservingMonoid n) _)
    refine ⟨⟨f'.1 * cyclicShift n ^ (n - k), hβ_mem⟩, Subtype.ext ?_⟩
    change α.1 * (f'.1 * cyclicShift n ^ (n - k)) * α.1 = α.1
    rw [hα]
    calc (cyclicShift n ^ k * f) * (f'.1 * cyclicShift n ^ (n - k)) * (cyclicShift n ^ k * f)
        = cyclicShift n ^ k * (f * f'.1 *
            (cyclicShift n ^ (n - k) * cyclicShift n ^ k) * f) := by
          simp only [mul_assoc]
      _ = cyclicShift n ^ k * (f * f'.1 * f) := by
          rw [← pow_add, Nat.sub_add_cancel hk.le, cyclicShift_pow_n, mul_one]
      _ = cyclicShift n ^ k * f := by rw [hf'eq]

/-- $\mathrm{OP}_n$ is a regular subsemigroup of `(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_orientationPreservingMonoid (n : ℕ) :
    IsRegularSubsemigroup (orientationPreservingMonoid n).toSubsemigroup := by
  rw [isRegularSubsemigroup_iff]
  intro a ha
  obtain ⟨x, hx⟩ := isRegular_orientationPreservingMonoid n ⟨a, ha⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- In $\mathrm{OP}_n$, $\alpha \le_{\mathcal{L}} \beta$ holds iff
$\mathrm{im}(\alpha) \subseteq \mathrm{im}(\beta)$. -/
theorem orientationPreservingMonoid_greenLLE_iff_range_subset {n : ℕ}
    {α β : orientationPreservingMonoid n} :
    GreenLLE α β ↔ Set.range α.1.unop ⊆ Set.range β.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingMonoid n).greenLLE_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenLLE_iff_range_subset

/-- In $\mathrm{OP}_n$, $\alpha \le_{\mathcal{R}} \beta$ holds iff
$\ker(\beta) \le \ker(\alpha)$. -/
theorem orientationPreservingMonoid_greenRLE_iff_ker_le {n : ℕ}
    {α β : orientationPreservingMonoid n} :
    GreenRLE α β ↔ Setoid.ker β.1.unop ≤ Setoid.ker α.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingMonoid n).greenRLE_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenRLE_iff_ker_le

/-- In $\mathrm{OP}_n$, $\alpha \mathrel{\mathcal{R}} \beta$ holds iff
$\ker(\alpha) = \ker(\beta)$. -/
theorem orientationPreservingMonoid_greenR_iff_ker_eq {n : ℕ}
    {α β : orientationPreservingMonoid n} :
    GreenR α β ↔ Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingMonoid n).greenR_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenR_iff_ker_eq

/-- In $\mathrm{OP}_n$, $\alpha \mathrel{\mathcal{L}} \beta$ holds iff
$\mathrm{im}(\alpha) = \mathrm{im}(\beta)$. -/
theorem orientationPreservingMonoid_greenL_iff_range_eq {n : ℕ}
    {α β : orientationPreservingMonoid n} :
    GreenL α β ↔ Set.range α.1.unop = Set.range β.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingMonoid n).greenL_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenL_iff_range_eq

/-- In $\mathrm{OP}_n$, $\alpha \mathrel{\mathcal{H}} \beta$ holds iff
$\mathrm{im}(\alpha) = \mathrm{im}(\beta)$ and $\ker(\alpha) = \ker(\beta)$. -/
theorem orientationPreservingMonoid_greenH_iff {n : ℕ}
    {α β : orientationPreservingMonoid n} :
    GreenH α β ↔
      Set.range α.1.unop = Set.range β.1.unop ∧
        Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  rw [greenH_iff, orientationPreservingMonoid_greenL_iff_range_eq,
    orientationPreservingMonoid_greenR_iff_ker_eq]

/-- Since $\mathrm{OP}_n$ is finite, $\mathcal{D} = \mathcal{J}$ on $\mathrm{OP}_n$. -/
theorem orientationPreservingMonoid_greenD_eq_greenJ (n : ℕ) :
    GreenD (S := orientationPreservingMonoid n) = GreenJ :=
  have : Finite (orientationPreservingMonoid n) := finite_orientationPreservingMonoid n
  (isStable_of_finite (S := orientationPreservingMonoid n)).greenD_eq_greenJ

/-- For any `k : ℕ` and `f ∈ orderPreservingMonoid n`, `a^k f` belongs to
`orientationPreservingMonoid n`. -/
lemma cyclicShift_pow_mul_mem_op {n : ℕ} (k : ℕ) (f : orderPreservingMonoid n) :
    cyclicShift n ^ k * f.1 ∈ orientationPreservingMonoid n :=
  (orientationPreservingMonoid n).mul_mem
    ((orientationPreservingMonoid n).pow_mem (cyclicShift_mem_orientationPreservingMonoid n) _)
    (orderPreservingMonoid_le_orientationPreservingMonoid n f.2)

private lemma range_cyclicShift_pow_mul_unop {n : ℕ} (k : ℕ)
    (f : (Function.End (Fin n))ᵐᵒᵖ) :
    Set.range (cyclicShift n ^ k * f).unop = Set.range f.unop := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext y
    exact y.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(cyclicShift n ^ k).unop x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x - Fin.ofNat n k, ?_⟩
      change f.unop ((cyclicShift n ^ k).unop (x - Fin.ofNat n k)) = f.unop x
      rw [cyclicShift_pow_unop, sub_add_cancel]

/-- For $\alpha = a^k f$ and $\beta = a^m g$ with $f, g \in O_n$,
$\alpha \mathrel{\mathcal{L}} \beta$ in $\mathrm{OP}_n$ iff $f \mathrel{\mathcal{L}} g$ in $O_n$. -/
theorem orientationPreservingMonoid_greenL_iff_orderPreservingMonoid {n : ℕ} (k m : ℕ)
    (f g : orderPreservingMonoid n) :
    GreenL
      (⟨cyclicShift n ^ k * f.1, cyclicShift_pow_mul_mem_op k f⟩ :
        orientationPreservingMonoid n)
      ⟨cyclicShift n ^ m * g.1, cyclicShift_pow_mul_mem_op m g⟩ ↔ GreenL f g := by
  rw [orientationPreservingMonoid_greenL_iff_range_eq,
    (isRegularSubsemigroup_orderPreservingMonoid n).greenL_iff]
  conv_rhs =>
    rw [← MulOpposite.op_unop f.1, ← MulOpposite.op_unop g.1, endOp_greenL_iff_range_eq]
  change Set.range (cyclicShift n ^ k * f.1).unop =
    Set.range (cyclicShift n ^ m * g.1).unop ↔ Set.range f.1.unop = Set.range g.1.unop
  simp only [range_cyclicShift_pow_mul_unop]

private lemma fin_neg_one_val {n : ℕ} [NeZero n] : (-1 : Fin n).val = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  simp [Fin.coe_neg_one]

private lemma fin_ofNat_one {n : ℕ} [NeZero n] : Fin.ofNat n 1 = 1 := by
  ext
  simp

/-- For $n \ge 3$, $f \mathrel{\mathcal{R}} g$ in $O_n$ does not imply
$a^k f \mathrel{\mathcal{R}} a^m g$ in $\mathrm{OP}_n$. -/
theorem exists_orderPreserving_greenR_and_not_orientationPreserving_greenR {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ (f g : orderPreservingMonoid n) (k m : ℕ), k < n ∧ m < n ∧ GreenR f g ∧
      ¬ GreenR
        (⟨cyclicShift n ^ k * f.1, cyclicShift_pow_mul_mem_op k f⟩ :
          orientationPreservingMonoid n)
        ⟨cyclicShift n ^ m * g.1, cyclicShift_pow_mul_mem_op m g⟩ := by
  have : NeZero n := ⟨by omega⟩
  let fFun : Function.End (Fin n) := fun x ↦ if x.1 ≤ 1 then ⟨1, by omega⟩ else x
  let gFun : Function.End (Fin n) := fun x ↦ if x.1 ≤ 1 then 0 else x
  have hf_mono : Monotone fFun := fun x y hxy ↦ by
    dsimp only [fFun]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.mk_le_mk.mpr (by have : x.1 ≤ y.1 := hxy; omega)
    · exfalso; have : x.1 ≤ y.1 := hxy; omega
    · exact hxy
  have hg_mono : Monotone gFun := fun x y hxy ↦ by
    dsimp only [gFun]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le y
    · exfalso; have : x.1 ≤ y.1 := hxy; omega
    · exact hxy
  let f : orderPreservingMonoid n := ⟨MulOpposite.op fFun, hf_mono⟩
  let g : orderPreservingMonoid n := ⟨MulOpposite.op gFun, hg_mono⟩
  refine ⟨f, g, n - 1, 1, by omega, by omega, ?_, ?_⟩
  · rw [(isRegularSubsemigroup_orderPreservingMonoid n).greenR_iff,
      ← MulOpposite.op_unop f.1, ← MulOpposite.op_unop g.1, endOp_greenR_iff_ker_eq]
    ext x y
    change fFun x = fFun y ↔ gFun x = gFun y
    dsimp only [fFun, gFun]
    by_cases hx : x.1 ≤ 1 <;> by_cases hy : y.1 ≤ 1
    · simp [hx, hy]
    · simp only [hx, ↓reduceIte, hy, Fin.ext_iff, Fin.val_zero]
      omega
    · simp only [hx, ↓reduceIte, hy, Fin.ext_iff, Fin.val_zero]
      omega
    · simp [hx, hy]
  · rw [orientationPreservingMonoid_greenR_iff_ker_eq]
    intro hker
    have h1 : Fin.ofNat n (n - 1) = (-1 : Fin n) := by
      ext
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), fin_neg_one_val]
    have h2 : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h3 : (2 : Fin n).val = 2 := by
      change (2 % n) = 2
      exact Nat.mod_eq_of_lt (by omega)
    have hf12 : (cyclicShift n ^ (n - 1) * f.1).unop 1 =
        (cyclicShift n ^ (n - 1) * f.1).unop 2 := by
      change fFun ((cyclicShift n ^ (n - 1)).unop 1) =
        fFun ((cyclicShift n ^ (n - 1)).unop 2)
      rw [cyclicShift_pow_unop, cyclicShift_pow_unop, h1]
      have h1_eq : (1 : Fin n) + -1 = 0 := add_neg_cancel 1
      have h2_eq : (2 : Fin n) + -1 = 1 := by
        ext
        rw [Fin.val_add, fin_neg_one_val, h3, h2]
        rw [show 2 + (n - 1) = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1_eq, h2_eq]
      dsimp only [fFun]
      split_ifs with h0 h1
      · rfl
      · exfalso; rw [h2] at h1; omega
      · exfalso; rw [Fin.val_zero] at h0; omega
      · exfalso; rw [Fin.val_zero] at h0; omega
    have hg12 : (cyclicShift n ^ 1 * g.1).unop 1 = (cyclicShift n ^ 1 * g.1).unop 2 :=
      (Setoid.ext_iff.mp hker 1 2).mp hf12
    change gFun ((cyclicShift n ^ 1).unop 1) = gFun ((cyclicShift n ^ 1).unop 2) at hg12
    rw [cyclicShift_pow_unop, cyclicShift_pow_unop, fin_ofNat_one] at hg12
    have h1p1 : (1 : Fin n) + 1 = 2 := by
      ext
      rw [Fin.val_add, h2, h3, Nat.mod_eq_of_lt (by omega)]
    rw [h1p1] at hg12
    have h2_not : ¬ (2 : Fin n).1 ≤ 1 := by omega
    have hg_left : gFun 2 = 2 := by dsimp only [gFun]; split_ifs; rfl
    rw [hg_left] at hg12
    have h2p1 : ((2 : Fin n) + 1).val = if n = 3 then 0 else 3 := by
      rw [Fin.val_add, h3, h2]
      split_ifs with hn3
      · subst hn3; decide
      · exact Nat.mod_eq_of_lt (by omega)
    have hval := congrArg Fin.val hg12
    dsimp only [gFun] at hval
    split_ifs at hval with hle
    · rw [Fin.val_zero, h3] at hval; omega
    · rw [h3, h2p1] at hval
      (split_ifs at hval; omega)

/-- For $n \ge 3$, $a^k f \mathrel{\mathcal{R}} a^m g$ in $\mathrm{OP}_n$ does not imply
$f \mathrel{\mathcal{R}} g$ in $O_n$. -/
theorem exists_orientationPreserving_greenR_and_not_orderPreserving_greenR {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ (f g : orderPreservingMonoid n) (k m : ℕ), k < n ∧ m < n ∧
      GreenR
        (⟨cyclicShift n ^ k * f.1, cyclicShift_pow_mul_mem_op k f⟩ :
          orientationPreservingMonoid n)
        ⟨cyclicShift n ^ m * g.1, cyclicShift_pow_mul_mem_op m g⟩ ∧ ¬ GreenR f g := by
  have : NeZero n := ⟨by omega⟩
  let fFun : Function.End (Fin n) := fun x ↦ if x.1 ≤ 1 then 0 else ⟨x.1 - 1, by omega⟩
  let gFun : Function.End (Fin n) := fun x ↦ if x.1 = n - 2 then ⟨n - 1, by omega⟩ else x
  have hf_mono : Monotone fFun := fun x y hxy ↦ by
    dsimp only [fFun]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso; have : x.1 ≤ y.1 := hxy; omega
    · exact Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hxy 1)
  have hg_mono : Monotone gFun := fun x y hxy ↦ by
    dsimp only [gFun]
    have hxlt : x.1 < n := x.isLt
    have hylt : y.1 < n := y.isLt
    have hle : x.1 ≤ y.1 := hxy
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.mk_le_mk.mpr (by omega)
    · exact Fin.mk_le_mk.mpr (by omega)
    · exact hxy
  let f : orderPreservingMonoid n := ⟨MulOpposite.op fFun, hf_mono⟩
  let g : orderPreservingMonoid n := ⟨MulOpposite.op gFun, hg_mono⟩
  refine ⟨f, g, 1, n - 1, by omega, by omega, ?_, ?_⟩
  · rw [orientationPreservingMonoid_greenR_iff_ker_eq]
    ext x y
    change fFun ((cyclicShift n ^ 1).unop x) = fFun ((cyclicShift n ^ 1).unop y) ↔
      gFun ((cyclicShift n ^ (n - 1)).unop x) = gFun ((cyclicShift n ^ (n - 1)).unop y)
    have hcs1 : ∀ u : Fin n, (cyclicShift n ^ 1).unop u = u + 1 := fun u ↦ by
      rw [cyclicShift_pow_unop, fin_ofNat_one]
    have hnm1 : Fin.ofNat n (n - 1) = (-1 : Fin n) := by
      ext
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), fin_neg_one_val]
    have hcs2 : ∀ u : Fin n, (cyclicShift n ^ (n - 1)).unop u = u - 1 := fun u ↦ by
      rw [cyclicShift_pow_unop, hnm1, sub_eq_add_neg]
    rw [hcs1 x, hcs1 y, hcs2 x, hcs2 y]
    have h1val : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hadd1_le1 : ∀ w : Fin n, (w + 1).1 ≤ 1 ↔ w = 0 ∨ w = -1 := fun w ↦ by
      constructor
      · intro hw
        rcases Nat.eq_zero_or_pos w.1 with hw0 | hwpos
        · left; exact Fin.ext hw0
        · have hlt : w.1 + 1 ≤ n := w.isLt
          rcases eq_or_lt_of_le hlt with hwn | hwn
          · right; ext; rw [fin_neg_one_val]; omega
          · have hval : (w + 1).1 = w.1 + 1 := by
              rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hwn]
            omega
      · rintro (rfl | rfl)
        · rw [zero_add, h1val]
        · simp
    have hneg1val : (-1 : Fin n).val = n - 1 := fin_neg_one_val
    have hsub1_eq : ∀ w : Fin n, (w - 1).1 = n - 2 ↔ w = -1 := fun w ↦ by
      constructor
      · intro hw
        have h2 := congrArg (· + 1) (Fin.ext hw : w - 1 = ⟨n - 2, by omega⟩)
        rw [sub_add_cancel] at h2
        rw [h2]
        ext
        rw [Fin.val_add, h1val, hneg1val]
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rintro rfl
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [h1val, hneg1val]; omega)),
          hneg1val, h1val]
        omega
    have hsub1_neg1 : ∀ w : Fin n, (w - 1).1 = n - 1 ↔ w = 0 := fun w ↦ by
      constructor
      · intro hw
        have h2 := congrArg (· + 1) (Fin.ext (by rw [hw, hneg1val]) : w - 1 = -1)
        simpa using h2
      · rintro rfl
        simp [hneg1val]
    have hf_ker : ∀ u v : Fin n, fFun (u + 1) = fFun (v + 1) ↔
        ((u = 0 ∨ u = -1) ∧ (v = 0 ∨ v = -1)) ∨ u = v := fun u v ↦ by
      dsimp only [fFun]
      split_ifs with hu hv hv
      · simp [(hadd1_le1 u).mp hu, (hadd1_le1 v).mp hv]
      · constructor
        · intro h
          have hv0 : (0 : ℕ) = (v + 1).1 - 1 := congrArg Fin.val h
          omega
        · rintro (⟨-, h⟩ | rfl)
          · exact absurd ((hadd1_le1 v).mpr h) hv
          · exact absurd hu hv
      · constructor
        · intro h
          have hu0 : (u + 1).1 - 1 = (0 : ℕ) := congrArg Fin.val h
          omega
        · rintro (⟨h, -⟩ | rfl)
          · exact absurd ((hadd1_le1 u).mpr h) hu
          · exact absurd hv hu
      · constructor
        · intro h
          have hv' : (u + 1).1 = (v + 1).1 := by
            have hval := congrArg Fin.val h
            dsimp only at hval
            omega
          exact Or.inr (add_right_cancel (Fin.ext hv'))
        · rintro (⟨h, -⟩ | rfl)
          · exact absurd ((hadd1_le1 u).mpr h) hu
          · rfl
    have hg_ker : ∀ u v : Fin n, gFun (u - 1) = gFun (v - 1) ↔
        ((u = 0 ∨ u = -1) ∧ (v = 0 ∨ v = -1)) ∨ u = v := fun u v ↦ by
      dsimp only [gFun]
      split_ifs with hu hv hv
      · simp [(hsub1_eq u).mp hu, (hsub1_eq v).mp hv]
      · constructor
        · intro h
          have hval : (v - 1).1 = n - 1 := (congrArg Fin.val h).symm
          exact Or.inl ⟨Or.inr ((hsub1_eq u).mp hu), Or.inl ((hsub1_neg1 v).mp hval)⟩
        · rintro (⟨-, hv0 | hvneg⟩ | rfl)
          · subst hv0
            ext; dsimp; rw [Fin.val_sub, Fin.val_zero, h1val, Nat.mod_eq_of_lt (by omega)]; omega
          · exact absurd ((hsub1_eq v).mpr hvneg) hv
          · exact absurd hu hv
      · constructor
        · intro h
          have hval : (u - 1).1 = n - 1 := congrArg Fin.val h
          exact Or.inl ⟨Or.inl ((hsub1_neg1 u).mp hval), Or.inr ((hsub1_eq v).mp hv)⟩
        · rintro (⟨hu0 | huneg, -⟩ | rfl)
          · subst hu0
            ext; dsimp; rw [Fin.val_sub, Fin.val_zero, h1val, Nat.mod_eq_of_lt (by omega)]; omega
          · exact absurd ((hsub1_eq u).mpr huneg) hu
          · exact absurd hv hu
      · constructor
        · intro h
          exact Or.inr (sub_left_inj.mp h)
        · rintro (⟨hu0 | huneg, hv0 | hvneg⟩ | rfl)
          · subst hu0; subst hv0; rfl
          · exact absurd ((hsub1_eq v).mpr hvneg) hv
          · exact absurd ((hsub1_eq u).mpr huneg) hu
          · exact absurd ((hsub1_eq u).mpr huneg) hu
          · rfl
    rw [hf_ker, hg_ker]
  · rw [(isRegularSubsemigroup_orderPreservingMonoid n).greenR_iff,
      ← MulOpposite.op_unop f.1, ← MulOpposite.op_unop g.1, endOp_greenR_iff_ker_eq]
    intro hker
    have h1val : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hf01 : fFun 0 = fFun 1 := by
      dsimp only [fFun]
      split_ifs with h0 h1
      · rfl
      · exfalso; rw [h1val] at h1; omega
      · exfalso; rw [Fin.val_zero] at h0; omega
      · exfalso; rw [Fin.val_zero] at h0; omega
    have hg01 : gFun 0 = gFun 1 := (Setoid.ext_iff.mp hker 0 1).mp hf01
    have hval := congrArg Fin.val hg01
    dsimp only [gFun] at hval
    split_ifs at hval with h0eq h1eq
    · rw [Fin.val_zero] at h0eq; omega
    · rw [Fin.val_zero] at h0eq; omega
    · dsimp only at hval; rw [Fin.val_zero] at hval; omega
    · rw [Fin.val_zero, h1val] at hval; omega

end RegularityAndGreenRelations

section KernelInitialPointsAndRankCoding

/-- The set of initial points of the kernel classes of `α : (Function.End (Fin n))ᵐᵒᵖ`,
consisting of all `x : Fin n` with `α.unop (x - 1) ≠ α.unop x`. When `α ∈ OP_n` has rank at
least `2`, this is precisely the set of clockwise initial points of its kernel classes. -/
noncomputable def kernelInitialPoints {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦
    have : NeZero n := ⟨x.pos.ne'⟩
    α.unop (x - 1) ≠ α.unop x

/-- Definitional unfolding of `Papers.arxiv_2611_20987.kernelInitialPoints`. -/
lemma kernelInitialPoints_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    kernelInitialPoints α =
      @Finset.filter (Fin n) (fun x ↦
        have : NeZero n := ⟨x.pos.ne'⟩
        α.unop (x - 1) ≠ α.unop x) (Classical.decPred _) Finset.univ := by
  classical
  ext x
  simp [kernelInitialPoints]

/-- Membership characterization for `Papers.arxiv_2611_20987.kernelInitialPoints`. -/
@[simp, grind =] theorem mem_kernelInitialPoints_iff {n : ℕ} [NeZero n]
    {α : (Function.End (Fin n))ᵐᵒᵖ} {x : Fin n} :
    x ∈ kernelInitialPoints α ↔ α.unop (x - 1) ≠ α.unop x := by
  classical
  simp [kernelInitialPoints]

private lemma rankIndex_nonempty_fin {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t}) : NeZero n := by
  have hpos : 0 < K.1.card := K.2.symm ▸ NeZero.pos t
  obtain ⟨x, _⟩ := Finset.card_pos.mp hpos
  exact ⟨x.pos.ne'⟩

/-- Clockwise block index `j : Fin t` of `x : Fin n` relative to the sorted set `K` of
initial points (`a_0 < ... < a_{t-1}`). -/
def rankIndex {n t : ℕ} [NeZero t] (K : {K : Finset (Fin n) // K.card = t})
    (x : Fin n) : Fin t :=
  have : NeZero n := ⟨x.pos.ne'⟩
  let a : Fin t ↪o Fin n := K.1.orderEmbOfFin K.2
  let S : Finset (Fin t) := Finset.univ.filter fun j ↦ a j - a 0 ≤ x - a 0
  have h0 : (0 : Fin t) ∈ S := by simp [S]
  S.max' ⟨0, h0⟩

private lemma orderEmb_sub_zero_strictMono {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t}) :
    StrictMono fun j : Fin t ↦ K.1.orderEmbOfFin K.2 j - K.1.orderEmbOfFin K.2 0 := by
  intro j₁ j₂ hlt
  let a := K.1.orderEmbOfFin K.2
  have h01 : a 0 ≤ a j₁ := a.monotone (Fin.zero_le j₁)
  have h02 : a 0 ≤ a j₂ := a.monotone (Fin.zero_le j₂)
  have h12 : a j₁ < a j₂ := a.strictMono hlt
  rw [Fin.lt_def, Fin.coe_sub_iff_le.mpr h01, Fin.coe_sub_iff_le.mpr h02]
  have h01' : (a 0).1 ≤ (a j₁).1 := h01
  have h12' : (a j₁).1 < (a j₂).1 := h12
  omega

private lemma rankIndex_mem {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t}) (x : Fin n) :
    K.1.orderEmbOfFin K.2 (rankIndex K x) - K.1.orderEmbOfFin K.2 0 ≤
      x - K.1.orderEmbOfFin K.2 0 := by
  have : NeZero n := ⟨x.pos.ne'⟩
  let a := K.1.orderEmbOfFin K.2
  let S : Finset (Fin t) := Finset.univ.filter fun j ↦ a j - a 0 ≤ x - a 0
  have h0 : (0 : Fin t) ∈ S := by simp [S]
  exact (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2

private lemma le_rankIndex {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t}) {x : Fin n} {j : Fin t}
    (hj : K.1.orderEmbOfFin K.2 j - K.1.orderEmbOfFin K.2 0 ≤
      x - K.1.orderEmbOfFin K.2 0) :
    j ≤ rankIndex K x := by
  have : NeZero n := ⟨x.pos.ne'⟩
  let a := K.1.orderEmbOfFin K.2
  let S : Finset (Fin t) := Finset.univ.filter fun k ↦ a k - a 0 ≤ x - a 0
  have h0 : (0 : Fin t) ∈ S := by simp [S]
  exact Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

private lemma rankIndex_orderEmb {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t}) (j : Fin t) :
    rankIndex K (K.1.orderEmbOfFin K.2 j) = j := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    have hlt' := (orderEmb_sub_zero_strictMono K) hlt
    exact (not_le_of_gt hlt') (rankIndex_mem K (K.1.orderEmbOfFin K.2 j))
  · exact le_rankIndex K le_rfl

private lemma rankIndex_add_monotone {n t : ℕ} [NeZero t] [NeZero n]
    (K : {K : Finset (Fin n) // K.card = t}) :
    Monotone fun u : Fin n ↦ rankIndex K (u + K.1.orderEmbOfFin K.2 0) := by
  intro u v huv
  refine le_rankIndex K ?_
  have hu := rankIndex_mem K (u + K.1.orderEmbOfFin K.2 0)
  rw [add_sub_cancel_right] at hu ⊢
  exact hu.trans huv

/-- Coding map $\Phi(K, R, i) \in \mathrm{OP}_n$: given two $t$-element subsets
$K, R \subseteq \mathrm{Fin}\, n$ ($a_0 < \cdots < a_{t-1}$ in $K$, $r_0 < \cdots < r_{t-1}$ in
$R$) and an offset $i \in \mathrm{Fin}\, t$, $\Phi(K, R, i)$ sends the clockwise cyclic interval
$[a_j, a_{j+1} - 1]$ to $r_{j - i}$. -/
def rankTripleToOP {n t : ℕ} (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t) :
    orientationPreservingMonoid n :=
  if ht : t = 0 then (ht ▸ i).elim0
  else
    have : NeZero t := ⟨ht⟩
    let r : Fin t ↪o Fin n := R.1.orderEmbOfFin R.2
    let f : Function.End (Fin n) := fun x ↦ r (rankIndex K x - i)
    ⟨MulOpposite.op f, by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact isCyclicSeq_zero _
      · have : NeZero n := ⟨hn.ne'⟩
        let a0 : Fin n := K.1.orderEmbOfFin K.2 0
        rw [mem_orientationPreservingMonoid_iff]
        change IsCyclicSeq f
        rw [← IsCyclicSeq.rotate f a0]
        have hcyc_r : IsCyclicSeq (fun j : Fin t ↦ r (j - i)) := by
          have hrot : (fun j : Fin t ↦ r (j - i)) = fun j : Fin t ↦ r (j + (-i)) := by
            funext j; rw [sub_eq_add_neg]
          rw [hrot, IsCyclicSeq.rotate r (-i)]
          exact IsCyclicSeq.of_monotone r.monotone
        exact isCyclicSeq_comp_of_isCyclicSeq hcyc_r
          (IsCyclicSeq.of_monotone (rankIndex_add_monotone K))⟩

/-- Evaluation of `Papers.arxiv_2611_20987.rankTripleToOP K R i` at an arbitrary point
`x : Fin n`. -/
theorem rankTripleToOP_apply {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t) (x : Fin n) :
    (rankTripleToOP K R i).1.unop x = R.1.orderEmbOfFin R.2 (rankIndex K x - i) := by
  dsimp only [rankTripleToOP]
  split_ifs with ht
  · exact absurd ht (NeZero.ne t)
  · rfl

/-- Evaluation of `Papers.arxiv_2611_20987.rankTripleToOP K R i` on the $j$-th element of $K$:
$\Phi(K, R, i)(a_j) = r_{j - i}$. -/
@[simp] theorem rankTripleToOP_apply_orderEmb {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i j : Fin t) :
    (rankTripleToOP K R i).1.unop (K.1.orderEmbOfFin K.2 j) =
      R.1.orderEmbOfFin R.2 (j - i) := by
  rw [rankTripleToOP_apply, rankIndex_orderEmb]

/-- The image `Finset` of `Papers.arxiv_2611_20987.rankTripleToOP K R i` is `R`. -/
@[simp] theorem image_rankTripleToOP {n t : ℕ}
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t) :
    Finset.univ.image (rankTripleToOP K R i).1.unop = R.1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact i.elim0
  · have : NeZero t := ⟨ht.ne'⟩
    ext y
    change y ∈ Finset.univ.image (fun x ↦ (rankTripleToOP K R i).1.unop x) ↔ y ∈ R.1
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, -, rfl⟩
      rw [rankTripleToOP_apply]
      exact Finset.orderEmbOfFin_mem R.1 R.2 _
    · intro hy
      obtain ⟨k, hk⟩ := (R.1.orderIsoOfFin R.2).surjective ⟨y, hy⟩
      have hky : R.1.orderEmbOfFin R.2 k = y := congrArg Subtype.val hk
      refine ⟨K.1.orderEmbOfFin K.2 (k + i), Finset.mem_univ _, ?_⟩
      rw [rankTripleToOP_apply_orderEmb, add_sub_cancel_right, hky]

/-- The range of `Papers.arxiv_2611_20987.rankTripleToOP K R i` is `(R : Set (Fin n))`. -/
@[simp] theorem range_rankTripleToOP {n t : ℕ}
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t) :
    Set.range (rankTripleToOP K R i).1.unop = (R.1 : Set (Fin n)) := by
  change Set.range (fun x ↦ (rankTripleToOP K R i).1.unop x) = (R.1 : Set (Fin n))
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
  congr 1
  exact image_rankTripleToOP K R i

private lemma rankIndex_orderEmb_sub_one {n t : ℕ} [NeZero t] [NeZero n]
    (K : {K : Finset (Fin n) // K.card = t}) (j : Fin t) :
    rankIndex K (K.1.orderEmbOfFin K.2 j - 1) = j - 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  subst hm
  let a := K.1.orderEmbOfFin K.2
  have ht_le_n : m + 1 ≤ n := by
    rw [← Nat.succ_eq_add_one, ← K.2]
    exact (Finset.card_le_univ K.1).trans_eq (Fintype.card_fin n)
  rcases eq_or_ne j 0 with rfl | hj0
  · have hlast : (0 : Fin (m + 1)) - 1 = Fin.last m := by
      ext
      rw [zero_sub, fin_neg_one_val, Fin.val_last, Nat.add_sub_cancel]
    rw [hlast]
    refine le_antisymm (Fin.le_last _) (le_rankIndex K ?_)
    have hneg1 : a 0 - 1 - a 0 = -1 := by
      rw [sub_right_comm, sub_self, zero_sub]
    rw [hneg1, Fin.le_def, fin_neg_one_val]
    omega
  · have hjval_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    have ht2 : 2 ≤ m + 1 := by
      have := j.isLt
      omega
    have h1n_val : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h1t_val : (1 : Fin (m + 1)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h1t_le : (1 : Fin (m + 1)) ≤ j := by
      rw [Fin.le_def, h1t_val]
      exact hjval_pos
    have hjm1_val : (j - 1 : Fin (m + 1)).val = j.1 - 1 := by
      rw [Fin.coe_sub_iff_le.mpr h1t_le, h1t_val]
    have hj_sub_lt : j - 1 < j := Fin.lt_def.mpr (by rw [hjm1_val]; omega)
    have ha0_le_sub : a 0 ≤ a (j - 1) := a.monotone (Fin.zero_le _)
    have ha_lt : a (j - 1) < a j := a.strictMono hj_sub_lt
    have ha_diff_pos : 1 ≤ (a j - a 0).1 := by
      rw [Fin.coe_sub_iff_le.mpr (a.monotone (Fin.zero_le j))]
      have h0j : (a 0).1 ≤ (a (j - 1)).1 := ha0_le_sub
      have hjl : (a (j - 1)).1 < (a j).1 := ha_lt
      omega
    have h1_le_diff : (1 : Fin n) ≤ a j - a 0 := by
      rw [Fin.le_def, h1n_val]
      exact ha_diff_pos
    have hsub_eq : a j - 1 - a 0 = (a j - a 0) - 1 := sub_right_comm (a j) 1 (a 0)
    apply le_antisymm
    · by_contra hnot
      rw [not_le] at hnot
      have hj_le : j ≤ rankIndex K (a j - 1) := by
        rw [Fin.le_def]
        have hlt_val : (j - 1).1 < (rankIndex K (a j - 1)).1 := hnot
        rw [hjm1_val] at hlt_val
        omega
      have hmem := rankIndex_mem K (a j - 1)
      have hle_j' : a j - a 0 ≤ a (rankIndex K (a j - 1)) - a 0 := by
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · rw [← heq]
        · exact ((orderEmb_sub_zero_strictMono K) hlt).le
      have hle_diff := hle_j'.trans hmem
      rw [hsub_eq, Fin.le_def, Fin.coe_sub_iff_le.mpr h1_le_diff, h1n_val,
        Fin.coe_sub_iff_le.mpr (a.monotone (Fin.zero_le j))] at hle_diff
      have hpos' : 1 ≤ (a j).1 - (a 0).1 := by
        have := ha_diff_pos
        rw [Fin.coe_sub_iff_le.mpr (a.monotone (Fin.zero_le j))] at this
        exact this
      omega
    · refine le_rankIndex K ?_
      rw [hsub_eq, Fin.le_def, Fin.coe_sub_iff_le.mpr h1_le_diff, h1n_val]
      have hlt_diff : (a (j - 1) - a 0).1 < (a j - a 0).1 :=
        (orderEmb_sub_zero_strictMono K) hj_sub_lt
      change (K.1.orderEmbOfFin K.2 (j - 1) - K.1.orderEmbOfFin K.2 0).1 <
        (a j - a 0).1 at hlt_diff
      omega

private lemma rankIndex_eq_of_not_mem {n t : ℕ} [NeZero t] [NeZero n]
    (K : {K : Finset (Fin n) // K.card = t}) {x : Fin n} (hx : x ∉ K.1) :
    rankIndex K (x - 1) = rankIndex K x := by
  let a := K.1.orderEmbOfFin K.2
  set j := rankIndex K x
  have hx_ne : x ≠ a j := fun h ↦ hx (h ▸ Finset.orderEmbOfFin_mem K.1 K.2 j)
  have hle_diff : a j - a 0 ≤ x - a 0 := rankIndex_mem K x
  have hne_diff : a j - a 0 ≠ x - a 0 := fun h ↦ hx_ne (sub_left_inj.mp h).symm
  have hlt_diff : a j - a 0 < x - a 0 := lt_of_le_of_ne hle_diff hne_diff
  have hn2 : 2 ≤ n := by
    have hlt_val : (a j - a 0).1 < (x - a 0).1 := hlt_diff
    have hxlt : (x - a 0).1 < n := (x - a 0).isLt
    omega
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h1_le : (1 : Fin n) ≤ x - a 0 := by
    rw [Fin.le_def, h1val]
    have hlt_val : (a j - a 0).1 < (x - a 0).1 := hlt_diff
    omega
  have hsub_eq : x - 1 - a 0 = (x - a 0) - 1 := sub_right_comm x 1 (a 0)
  apply le_antisymm
  · by_contra hnot
    rw [not_le] at hnot
    have hj_mem : a (rankIndex K (x - 1)) - a 0 ≤ x - 1 - a 0 := rankIndex_mem K (x - 1)
    rw [hsub_eq] at hj_mem
    have hlt_x : (x - a 0) - 1 < x - a 0 := by
      rw [Fin.lt_def, Fin.coe_sub_iff_le.mpr h1_le, h1val]
      have : 1 ≤ (x - a 0).1 := by
        have hlt_val : (a j - a 0).1 < (x - a 0).1 := hlt_diff
        omega
      omega
    have hle_x := hj_mem.trans hlt_x.le
    exact (not_le_of_gt hnot) (le_rankIndex K hle_x)
  · refine le_rankIndex K ?_
    rw [hsub_eq, Fin.le_def, Fin.coe_sub_iff_le.mpr h1_le, h1val]
    have hlt_val : (a j - a 0).1 < (x - a 0).1 := hlt_diff
    change (K.1.orderEmbOfFin K.2 j - K.1.orderEmbOfFin K.2 0).1 < (x - a 0).1 at hlt_val
    omega

/-- For $t \ge 2$, the kernel initial points of `Papers.arxiv_2611_20987.rankTripleToOP K R i`
equal `K`. -/
@[simp] theorem kernelInitialPoints_rankTripleToOP {n t : ℕ} (ht : 2 ≤ t)
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t) :
    kernelInitialPoints (rankTripleToOP K R i).1 = K.1 := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero n := rankIndex_nonempty_fin K
  ext x
  rw [mem_kernelInitialPoints_iff, rankTripleToOP_apply, rankTripleToOP_apply]
  have hinj : Function.Injective (fun j : Fin t ↦ R.1.orderEmbOfFin R.2 (j - i)) :=
    (R.1.orderEmbOfFin R.2).injective.comp sub_left_injective
  rw [hinj.ne_iff]
  constructor
  · intro hne
    by_contra hnot
    exact hne (rankIndex_eq_of_not_mem K hnot)
  · intro hx
    obtain ⟨j, hj⟩ := (K.1.orderIsoOfFin K.2).surjective ⟨x, hx⟩
    have hjx : K.1.orderEmbOfFin K.2 j = x := congrArg Subtype.val hj
    rw [← hjx, rankIndex_orderEmb_sub_one, rankIndex_orderEmb]
    intro heq
    have h10 : (1 : Fin t) = 0 := by
      have := congrArg (j - ·) heq
      simpa using this.symm
    have hval := congrArg Fin.val h10
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega

private lemma mem_finCyclicInterval_sub_one_iff {n : ℕ} [NeZero n] {c d : Fin n}
    (hne : d + 1 ≠ c) : c - 1 ∉ finCyclicInterval c d := by
  rw [mem_finCyclicInterval_iff, sub_sub_cancel_left]
  intro hle
  apply hne
  have hneg1 : (-1 : Fin n) ≤ d - c := hle
  have hmax : ∀ u : Fin n, u ≤ -1 := fun u ↦ by
    rw [Fin.le_def, fin_neg_one_val]
    omega
  have heq : d - c = -1 := le_antisymm (hmax _) hneg1
  have h2 := congrArg (· + c + 1) heq
  simpa [sub_add_cancel, add_assoc] using h2

private lemma sub_one_mem_finCyclicInterval_of_ne {n : ℕ} [NeZero n] {c d x : Fin n}
    (hx : x ∈ finCyclicInterval c d) (hxc : x ≠ c) : x - 1 ∈ finCyclicInterval c d := by
  rw [mem_finCyclicInterval_iff] at hx ⊢
  have h1val : (1 : Fin n).val = 1 := by
    have hn : 1 ≤ n := NeZero.pos n
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact absurd (Subsingleton.elim x c) hxc
    · rw [Fin.val_one', Nat.mod_eq_of_lt hlt]
  have hxpos : 1 ≤ (x - c).1 := by
    have hne0 : x - c ≠ 0 := sub_ne_zero.mpr hxc
    exact Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h)
  have h1_le : (1 : Fin n) ≤ x - c := by
    rw [Fin.le_def, h1val]
    exact hxpos
  rw [sub_right_comm]
  have hsub_le : (x - c) - 1 ≤ x - c := by
    rw [Fin.le_def, Fin.coe_sub_iff_le.mpr h1_le, h1val]
    omega
  exact hsub_le.trans hx

private lemma kernelInitialPoints_existsUnique_of_two_le {n : ℕ}
    {α : orientationPreservingMonoid n} (ht : 2 ≤ (Finset.univ.image α.1.unop).card)
    {y : Fin n} (hy : y ∈ Finset.univ.image α.1.unop) :
    ∃! x : Fin n, x ∈ kernelInitialPoints α.1 ∧ α.1.unop x = y := by
  have : NeZero n := ⟨y.pos.ne'⟩
  have hy_range : y ∈ Set.range α.1.unop := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, rfl⟩
  obtain ⟨c, d, hpre⟩ := isCyclicConvex_preimage_singleton α.2 hy_range
  have hpre_mem : ∀ z : Fin n, α.1.unop z = y ↔ z ∈ finCyclicInterval c d := fun z ↦
    Set.ext_iff.mp hpre z
  have hne : d + 1 ≠ c := by
    intro heq
    have hd : d = c - 1 := by
      have := congrArg (· - 1) heq
      simpa using this
    subst hd
    rw [finCyclicInterval_sub_one] at hpre_mem
    have hsub : (Finset.univ.image α.1.unop).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp hy₂
      have hx₁ : α.1.unop x₁ = y := (hpre_mem x₁).mpr (Set.mem_univ x₁)
      have hx₂ : α.1.unop x₂ = y := (hpre_mem x₂).mpr (Set.mem_univ x₂)
      exact hx₁.trans hx₂.symm
    omega
  have hc_mem : α.1.unop c = y := (hpre_mem c).mpr (left_mem_finCyclicInterval c d)
  have hcm1_not : c - 1 ∉ finCyclicInterval c d := mem_finCyclicInterval_sub_one_iff hne
  refine ⟨c, ⟨mem_kernelInitialPoints_iff.mpr fun heq ↦ hcm1_not ?_, hc_mem⟩, ?_⟩
  · exact (hpre_mem (c - 1)).mp (heq.trans hc_mem)
  · intro x ⟨hxK, hxy⟩
    by_contra hxc
    have hx_mem : x ∈ finCyclicInterval c d := (hpre_mem x).mp hxy
    have hxm1_mem : x - 1 ∈ finCyclicInterval c d :=
      sub_one_mem_finCyclicInterval_of_ne hx_mem hxc
    have hxm1_eq : α.1.unop (x - 1) = y := (hpre_mem (x - 1)).mpr hxm1_mem
    exact (mem_kernelInitialPoints_iff.mp hxK) (hxm1_eq.trans hxy.symm)

/-- For $\alpha \in \mathrm{OP}_n$ of rank $t \ge 2$, the set of kernel initial points has
cardinality $t = |\mathrm{im}(\alpha)|$. -/
theorem card_kernelInitialPoints_eq {n : ℕ} {α : orientationPreservingMonoid n}
    (ht : 2 ≤ (Finset.univ.image α.1.unop).card) :
    (kernelInitialPoints α.1).card = (Finset.univ.image α.1.unop).card := by
  symm
  refine Finset.card_bij'
    (fun y hy ↦ Classical.choose (kernelInitialPoints_existsUnique_of_two_le ht hy).exists)
    (fun x _ ↦ α.1.unop x) ?_ ?_ ?_ ?_
  · intro y hy
    exact (Classical.choose_spec (kernelInitialPoints_existsUnique_of_two_le ht hy).exists).1
  · intro x _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  · intro y hy
    exact (Classical.choose_spec (kernelInitialPoints_existsUnique_of_two_le ht hy).exists).2
  · intro x hx
    have hy : α.1.unop x ∈ Finset.univ.image α.1.unop :=
      Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact (kernelInitialPoints_existsUnique_of_two_le ht hy).unique
      (Classical.choose_spec (kernelInitialPoints_existsUnique_of_two_le ht hy).exists)
      ⟨hx, rfl⟩

private lemma strictMono_of_isCyclicSeq_of_injective_of_min {t n : ℕ} [NeZero t] (ht : 2 ≤ t)
    (b : Fin t → Fin n) (hcyc : IsCyclicSeq b) (hinj : Function.Injective b)
    (hmin : ∀ k : Fin t, b 0 ≤ b k) : StrictMono b := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  subst hm
  have hcyc' := isCyclicSeq_iff.mp hcyc
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  have hlast_ne0 : Fin.last m ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    rw [Fin.val_last, Fin.val_zero] at hval
    omega
  have hdrop_last : b (Fin.last m + 1) < b (Fin.last m) := by
    have hadd : Fin.last m + 1 = 0 := by
      ext
      rw [Fin.val_add, Fin.val_last, Fin.val_zero]
      have h1val : (1 : Fin (m + 1)).1 = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [h1val, Nat.mod_self]
    rw [hadd]
    exact lt_of_le_of_ne (hmin (Fin.last m)) (hinj.ne hlast_ne0.symm)
  have hk_ne_last : k.castSucc ≠ Fin.last m := fun heq ↦ by
    have hval := congrArg Fin.val heq
    rw [Fin.val_castSucc, Fin.val_last] at hval
    exact k.isLt.ne hval
  have hle : b k.castSucc ≤ b k.succ := by
    by_contra hnot
    rw [not_le] at hnot
    have hcast : k.castSucc + 1 = k.succ := by ext; simp
    have hdrop : b (k.castSucc + 1) < b k.castSucc := by simpa [hcast] using hnot
    exact hk_ne_last (hcyc' k.castSucc (Fin.last m) hdrop hdrop_last)
  have hne : k.castSucc ≠ k.succ := fun heq ↦ by
    have hval := congrArg Fin.val heq
    simp at hval
  exact lt_of_le_of_ne hle (hinj.ne hne)

/-- Every rank-$t$ ($t \ge 2$) element of $\mathrm{OP}_n$ is realized by
`Papers.arxiv_2611_20987.rankTripleToOP` from its kernel initial points, image, and some offset
`i : Fin t`. -/
lemma rankTripleToOP_of_alpha {n t : ℕ} (ht : 2 ≤ t)
    (α : {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = t}) :
    let K : {K : Finset (Fin n) // K.card = t} :=
      ⟨kernelInitialPoints α.1.1, (card_kernelInitialPoints_eq (α.2.symm ▸ ht)).trans α.2⟩
    let R : {R : Finset (Fin n) // R.card = t} :=
      ⟨Finset.univ.image α.1.1.unop, α.2⟩
    ∃ i : Fin t, rankTripleToOP K R i = α.1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  subst hm
  let K : {K : Finset (Fin n) // K.card = m + 1} :=
    ⟨kernelInitialPoints α.1.1, (card_kernelInitialPoints_eq (α.2.symm ▸ ht)).trans α.2⟩
  let R : {R : Finset (Fin n) // R.card = m + 1} :=
    ⟨Finset.univ.image α.1.1.unop, α.2⟩
  have : NeZero n := rankIndex_nonempty_fin K
  let a := K.1.orderEmbOfFin K.2
  let r := R.1.orderEmbOfFin R.2
  have hr0_mem : r 0 ∈ R.1 := Finset.orderEmbOfFin_mem R.1 R.2 0
  obtain ⟨x0, ⟨hx0K, hx0_eq⟩, _⟩ :=
    kernelInitialPoints_existsUnique_of_two_le (α.2.symm ▸ ht) hr0_mem
  obtain ⟨i, hi⟩ := (K.1.orderIsoOfFin K.2).surjective ⟨x0, hx0K⟩
  have hia : a i = x0 := congrArg Subtype.val hi
  refine ⟨i, Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))⟩
  rw [rankTripleToOP_apply]
  let b : Fin (m + 1) → Fin n := fun k ↦ α.1.1.unop (a (k + i))
  have hb_cyc : IsCyclicSeq b := by
    rw [show b = fun k ↦ (α.1.1.unop ∘ a) (k + i) from rfl]
    rw [IsCyclicSeq.rotate (α.1.1.unop ∘ a) i]
    exact isCyclicSeq_comp_of_isCyclicSeq α.1.2 (IsCyclicSeq.of_monotone a.monotone)
  have hb_inj : Function.Injective b := by
    intro k₁ k₂ heq
    have hk₁ : a (k₁ + i) ∈ K.1 := Finset.orderEmbOfFin_mem K.1 K.2 _
    have hk₂ : a (k₂ + i) ∈ K.1 := Finset.orderEmbOfFin_mem K.1 K.2 _
    have hy : α.1.1.unop (a (k₁ + i)) ∈ R.1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have huniq := kernelInitialPoints_existsUnique_of_two_le (α.2.symm ▸ ht) hy
    have heq_a : a (k₁ + i) = a (k₂ + i) :=
      huniq.unique ⟨hk₁, rfl⟩ ⟨hk₂, heq.symm⟩
    exact add_right_cancel (a.injective heq_a)
  have hb_min : ∀ k : Fin (m + 1), b 0 ≤ b k := fun k ↦ by
    have hmem : b k ∈ R.1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨m', hm'⟩ := (R.1.orderIsoOfFin R.2).surjective ⟨b k, hmem⟩
    have hmr : r m' = b k := congrArg Subtype.val hm'
    have hb0 : b 0 = r 0 := by dsimp only [b]; rw [zero_add, hia, hx0_eq]
    rw [hb0, ← hmr]
    exact r.monotone (Fin.zero_le m')
  have hb_strict : StrictMono b := strictMono_of_isCyclicSeq_of_injective_of_min ht b hb_cyc
    hb_inj hb_min
  have hb_img : Finset.univ.image b = R.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨k, rfl⟩ := hy
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin, R.2]
  have hb_eq_r : b = r := by
    have hemb : OrderEmbedding.ofStrictMono b hb_strict = R.1.orderEmbOfFin R.2 := by
      apply Finset.orderEmbOfFin_unique'
      intro k
      rw [← hb_img]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact congrArg (fun f : Fin (m + 1) ↪o Fin n ↦ (f : Fin (m + 1) → Fin n)) hemb
  have h_on_K : ∀ j : Fin (m + 1), r (j - i) = α.1.1.unop (a j) := fun j ↦ by
    have h := congrFun hb_eq_r (j - i)
    dsimp only [b] at h
    rw [sub_add_cancel] at h
    exact h.symm
  rw [h_on_K]
  have hyx : α.1.1.unop x ∈ Set.range α.1.1.unop := ⟨x, rfl⟩
  obtain ⟨c, d, hpre⟩ := isCyclicConvex_preimage_singleton α.1.2 hyx
  have hpre_mem : ∀ z : Fin n, α.1.1.unop z = α.1.1.unop x ↔ z ∈ finCyclicInterval c d :=
    fun z ↦ Set.ext_iff.mp hpre z
  have hne : d + 1 ≠ c := by
    intro heq
    have hd : d = c - 1 := by
      have := congrArg (· - 1) heq
      simpa using this
    subst hd
    rw [finCyclicInterval_sub_one] at hpre_mem
    have hsub : (Finset.univ.image α.1.1.unop).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp hy₂
      have hx₁ : α.1.1.unop x₁ = α.1.1.unop x := (hpre_mem x₁).mpr (Set.mem_univ x₁)
      have hx₂ : α.1.1.unop x₂ = α.1.1.unop x := (hpre_mem x₂).mpr (Set.mem_univ x₂)
      exact hx₁.trans hx₂.symm
    have := α.2
    omega
  have hc_mem : α.1.1.unop c = α.1.1.unop x := (hpre_mem c).mpr (left_mem_finCyclicInterval c d)
  have hcm1_not : c - 1 ∉ finCyclicInterval c d := mem_finCyclicInterval_sub_one_iff hne
  have hcK : c ∈ K.1 := mem_kernelInitialPoints_iff.mpr fun heq ↦
    hcm1_not ((hpre_mem (c - 1)).mp (heq.trans hc_mem))
  obtain ⟨j₀, hj₀⟩ := (K.1.orderIsoOfFin K.2).surjective ⟨c, hcK⟩
  have hj₀_eq : a j₀ = c := congrArg Subtype.val hj₀
  have hx_int : x ∈ finCyclicInterval (a j₀) d := hj₀_eq ▸ ((hpre_mem x).mp rfl)
  have hsucc_not : a (j₀ + 1) ∉ finCyclicInterval (a j₀) d := by
    intro hmem
    have hne_aj : a (j₀ + 1) ≠ a j₀ := fun heq ↦ by
      have h10 : j₀ + 1 = j₀ := a.injective heq
      have h1 : (1 : Fin (m + 1)) = 0 := by simpa using congrArg (· - j₀) h10
      have hval := congrArg Fin.val h1
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    have hm1 := sub_one_mem_finCyclicInterval_of_ne hmem hne_aj
    rw [hj₀_eq] at hm1 hmem
    have hmem_k : a (j₀ + 1) ∈ K.1 := Finset.orderEmbOfFin_mem K.1 K.2 _
    have hm1_eq : α.1.1.unop (a (j₀ + 1) - 1) = α.1.1.unop x := (hpre_mem _).mpr hm1
    have hj_eq : α.1.1.unop (a (j₀ + 1)) = α.1.1.unop x := (hpre_mem _).mpr hmem
    exact (mem_kernelInitialPoints_iff.mp hmem_k) (hm1_eq.trans hj_eq.symm)
  have hrank_eq : rankIndex K x = j₀ := by
    rw [mem_finCyclicInterval_iff] at hx_int hsucc_not
    rw [not_le] at hsucc_not
    have hx_lt_succ : x - a j₀ < a (j₀ + 1) - a j₀ := hx_int.trans_lt hsucc_not
    have h1val : (1 : Fin (m + 1)).1 = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hj_last : j₀ = Fin.last m
    · apply le_antisymm (hj_last ▸ Fin.le_last _)
      refine le_rankIndex K ?_
      have hj1 : j₀ + 1 = 0 := by
        ext
        rw [hj_last, Fin.val_add, Fin.val_last, Fin.val_zero, h1val, Nat.mod_self]
      rw [hj1] at hx_lt_succ
      have ha0_le : a 0 ≤ a j₀ := a.monotone (Fin.zero_le j₀)
      by_contra hnot
      rw [not_le, Fin.lt_def] at hnot
      have hsub1 : (a j₀ - a 0).1 = (a j₀).1 - (a 0).1 := Fin.coe_sub_iff_le.mpr ha0_le
      have hlt_aj : (x - a 0).1 < (a j₀ - a 0).1 := hnot
      have ha0_ne_aj : a 0 ≠ a j₀ := fun heq ↦ by
        have h0j := a.injective heq
        have hval := congrArg Fin.val h0j
        rw [Fin.val_zero, hj_last, Fin.val_last] at hval
        omega
      have ha0_lt_aj : a 0 < a j₀ := lt_of_le_of_ne ha0_le ha0_ne_aj
      have ha0_sub : (a 0 - a j₀).1 = n - (a j₀).1 + (a 0).1 := by
        rw [Fin.val_sub, Nat.mod_eq_of_lt (by
          have := (a j₀).isLt; have : (a 0).1 < (a j₀).1 := ha0_lt_aj; omega)]
      by_cases hx_lt_j0 : x < a j₀
      · have hx_sub : (x - a j₀).1 = n - (a j₀).1 + x.1 := by
          rw [Fin.val_sub, Nat.mod_eq_of_lt (by
            have := (a j₀).isLt; have : x.1 < (a j₀).1 := hx_lt_j0; omega)]
        rw [Fin.lt_def, hx_sub, ha0_sub] at hx_lt_succ
        have hx_lt_a0 : x.1 < (a 0).1 := by omega
        have : (x - a 0).1 = n - (a 0).1 + x.1 := by
          rw [Fin.val_sub, Nat.mod_eq_of_lt (by have := (a 0).isLt; omega)]
        have : (a j₀).1 < n := (a j₀).isLt
        omega
      · rw [not_lt] at hx_lt_j0
        have hx_ge_a0 : a 0 ≤ x := ha0_le.trans hx_lt_j0
        have hx_sub : (x - a 0).1 = x.1 - (a 0).1 := Fin.coe_sub_iff_le.mpr hx_ge_a0
        have : (a j₀).1 ≤ x.1 := hx_lt_j0
        omega
    · have hj_lt_last : j₀.1 < m := by
        have := j₀.isLt
        have : j₀.1 ≠ m := fun h ↦ hj_last (Fin.ext h)
        omega
      have hj1_lt : j₀ < j₀ + 1 := by
        rw [Fin.lt_def, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        omega
      have ha_sub_lt : (a j₀ - a 0) < (a (j₀ + 1) - a 0) :=
        orderEmb_sub_zero_strictMono K hj1_lt
      have hsucc_diff : a (j₀ + 1) - a j₀ = (a (j₀ + 1) - a 0) - (a j₀ - a 0) :=
        (sub_sub_sub_cancel_right (a (j₀ + 1)) (a j₀) (a 0)).symm
      have hx_diff_eq : x - a j₀ = (x - a 0) - (a j₀ - a 0) :=
        (sub_sub_sub_cancel_right x (a j₀) (a 0)).symm
      have hx_ge : a j₀ - a 0 ≤ x - a 0 := by
        by_contra hnot
        rw [not_le] at hnot
        have hx_diff_val : (x - a j₀).1 = n - (a j₀ - a 0).1 + (x - a 0).1 := by
          rw [hx_diff_eq, Fin.val_sub, Nat.mod_eq_of_lt]
          have : (a j₀ - a 0).1 < n := (a j₀ - a 0).isLt
          have : (x - a 0).1 < (a j₀ - a 0).1 := hnot
          omega
        have hsucc_val : (a (j₀ + 1) - a j₀).1 = (a (j₀ + 1) - a 0).1 - (a j₀ - a 0).1 := by
          rw [hsucc_diff, Fin.coe_sub_iff_le.mpr ha_sub_lt.le]
        rw [Fin.lt_def, hx_diff_val, hsucc_val] at hx_lt_succ
        have : (a (j₀ + 1) - a 0).1 < n := (a (j₀ + 1) - a 0).isLt
        omega
      have hx_lt : x - a 0 < a (j₀ + 1) - a 0 := by
        rw [hx_diff_eq, hsucc_diff, Fin.lt_def, Fin.coe_sub_iff_le.mpr hx_ge,
          Fin.coe_sub_iff_le.mpr ha_sub_lt.le] at hx_lt_succ
        have : (a j₀ - a 0).1 ≤ (x - a 0).1 := hx_ge
        exact Fin.lt_def.mpr (by omega)
      apply le_antisymm
      · by_contra hnot
        rw [not_le] at hnot
        have hj1_le : j₀ + 1 ≤ rankIndex K x := by
          rw [Fin.le_def, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
          exact Nat.succ_le_of_lt (Fin.lt_def.mp hnot)
        have hmem := rankIndex_mem K x
        have hle' : a (j₀ + 1) - a 0 ≤ a (rankIndex K x) - a 0 := by
          rcases eq_or_lt_of_le hj1_le with heq | hlt
          · rw [← heq]
          · exact ((orderEmb_sub_zero_strictMono K) hlt).le
        exact (not_le_of_gt hx_lt) (hle'.trans hmem)
      · exact le_rankIndex K hx_ge
  rw [hrank_eq, hj₀_eq]
  exact hc_mem

/-- For $t \ge 2$, `Papers.arxiv_2611_20987.rankTripleToOP` gives a bijection from triples
$(K, R, i)$ ($|K| = |R| = t$, $i \in \mathrm{Fin}\, t$) to elements of $\mathrm{OP}_n$ of
rank $t$. -/
noncomputable def rankTriplesEquivOP {n t : ℕ} (ht : 2 ≤ t) :
    {K : Finset (Fin n) // K.card = t} × {R : Finset (Fin n) // R.card = t} × Fin t ≃
      {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = t} where
  toFun p := ⟨rankTripleToOP p.1 p.2.1 p.2.2, by rw [image_rankTripleToOP, p.2.1.2]⟩
  invFun α :=
    let K : {K : Finset (Fin n) // K.card = t} :=
      ⟨kernelInitialPoints α.1.1, (card_kernelInitialPoints_eq (α.2.symm ▸ ht)).trans α.2⟩
    let R : {R : Finset (Fin n) // R.card = t} :=
      ⟨Finset.univ.image α.1.1.unop, α.2⟩
    ⟨K, R, Classical.choose (rankTripleToOP_of_alpha ht α)⟩
  left_inv p := by
    obtain ⟨K, R, i⟩ := p
    have : NeZero t := ⟨by omega⟩
    let α : {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = t} :=
      ⟨rankTripleToOP K R i, by rw [image_rankTripleToOP, R.2]⟩
    have hK : kernelInitialPoints α.1.1 = K.1 := kernelInitialPoints_rankTripleToOP ht K R i
    have hR : Finset.univ.image α.1.1.unop = R.1 := image_rankTripleToOP K R i
    let K' : {K : Finset (Fin n) // K.card = t} :=
      ⟨kernelInitialPoints α.1.1, (card_kernelInitialPoints_eq (α.2.symm ▸ ht)).trans α.2⟩
    let R' : {R : Finset (Fin n) // R.card = t} :=
      ⟨Finset.univ.image α.1.1.unop, α.2⟩
    have hK_eq : K' = K := Subtype.ext hK
    have hR_eq : R' = R := Subtype.ext hR
    have hi' := Classical.choose_spec (rankTripleToOP_of_alpha ht α)
    set i' := Classical.choose (rankTripleToOP_of_alpha ht α)
    change (K', R', i') = (K, R, i)
    have h_op : rankTripleToOP K R i' = rankTripleToOP K R i :=
      (congrArg₂ (fun k r ↦ rankTripleToOP k r i') hK_eq hR_eq).symm.trans hi'
    have hi_eq : i' = i := by
      have heval := congrArg (fun β : orientationPreservingMonoid n ↦
        β.1.unop (K.1.orderEmbOfFin K.2 0)) h_op
      rw [rankTripleToOP_apply_orderEmb, rankTripleToOP_apply_orderEmb] at heval
      have hsub := (R.1.orderEmbOfFin R.2).injective heval
      simpa using (congrArg (- ·) hsub)
    rw [hK_eq, hR_eq, hi_eq]
  right_inv α := Subtype.ext (Classical.choose_spec (rankTripleToOP_of_alpha ht α))

/-- For $t \ge 2$, the $\mathcal{H}$-class of `Papers.arxiv_2611_20987.rankTripleToOP K R i` in
$\mathrm{OP}_n$ is `{rankTripleToOP K R j | j : Fin t}`. -/
theorem greenHClass_rankTripleToOP {n t : ℕ} (ht : 2 ≤ t)
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t) :
    greenHClass (rankTripleToOP K R i) = Set.range (rankTripleToOP K R) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero n := rankIndex_nonempty_fin K
  ext β
  rw [mem_greenHClass_iff, orientationPreservingMonoid_greenH_iff]
  constructor
  · rintro ⟨hR, hK⟩
    have hcard : (Finset.univ.image β.1.unop).card = t := by
      have himg : Finset.univ.image β.1.unop = R.1 := by
        change Finset.univ.image (fun x ↦ β.1.unop x) = R.1
        rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
        change Set.range β.1.unop = (R.1 : Set (Fin n))
        rw [hR, range_rankTripleToOP]
      rw [himg, R.2]
    obtain ⟨⟨K', R', j⟩, hj⟩ := (rankTriplesEquivOP ht).surjective ⟨β, hcard⟩
    have hβ : rankTripleToOP K' R' j = β :=
      congrArg (Subtype.val :
        {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = t} →
          orientationPreservingMonoid n) hj
    have hR' : R' = R := by
      apply Subtype.ext
      rw [← Finset.coe_inj, ← range_rankTripleToOP K' R' j, hβ]
      change Set.range β.1.unop = (R.1 : Set (Fin n))
      rw [hR, range_rankTripleToOP]
    have hK' : K' = K := by
      apply Subtype.ext
      rw [← kernelInitialPoints_rankTripleToOP ht K' R' j, hβ]
      have hki : kernelInitialPoints β.1 = kernelInitialPoints (rankTripleToOP K R i).1 := by
        ext x
        simp only [mem_kernelInitialPoints_iff]
        have hker := Setoid.ext_iff.mp hK (x - 1) x
        exact not_congr hker
      rw [hki, kernelInitialPoints_rankTripleToOP ht K R i]
    refine ⟨j, ?_⟩
    rw [← hK', ← hR', hβ]
  · rintro ⟨j, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [range_rankTripleToOP, range_rankTripleToOP]
    · ext x y
      change (rankTripleToOP K R j).1.unop x = (rankTripleToOP K R j).1.unop y ↔
        (rankTripleToOP K R i).1.unop x = (rankTripleToOP K R i).1.unop y
      rw [rankTripleToOP_apply, rankTripleToOP_apply, rankTripleToOP_apply, rankTripleToOP_apply]
      have hinj1 : Function.Injective (fun m : Fin t ↦ R.1.orderEmbOfFin R.2 (m - j)) :=
        (R.1.orderEmbOfFin R.2).injective.comp sub_left_injective
      have hinj2 : Function.Injective (fun m : Fin t ↦ R.1.orderEmbOfFin R.2 (m - i)) :=
        (R.1.orderEmbOfFin R.2).injective.comp sub_left_injective
      rw [hinj1.eq_iff, hinj2.eq_iff]

/-- Order of $\mathcal{H}$-classes: for every $\alpha \in \mathrm{OP}_n$ of rank $t \ge 2$,
$|H_\alpha| = t$. -/
theorem natCard_greenHClass_of_two_le {n : ℕ} {α : orientationPreservingMonoid n}
    (ht : 2 ≤ (Finset.univ.image α.1.unop).card) :
    Nat.card (greenHClass α) = (Finset.univ.image α.1.unop).card := by
  set t := (Finset.univ.image α.1.unop).card
  obtain ⟨⟨K, R, i⟩, hα⟩ := (rankTriplesEquivOP ht).surjective ⟨α, rfl⟩
  have hα' : rankTripleToOP K R i = α :=
    congrArg (Subtype.val :
      {β : orientationPreservingMonoid n // (Finset.univ.image β.1.unop).card = t} →
        orientationPreservingMonoid n) hα
  rw [← hα', greenHClass_rankTripleToOP ht K R i]
  have hinj : Function.Injective (rankTripleToOP K R) := fun j₁ j₂ heq ↦ by
    have h := (rankTriplesEquivOP ht).injective (Subtype.ext heq :
      (rankTriplesEquivOP ht) (K, R, j₁) = (rankTriplesEquivOP ht) (K, R, j₂))
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  rw [Nat.card_congr (Equiv.ofInjective (rankTripleToOP K R) hinj).symm, Nat.card_fin]

end KernelInitialPointsAndRankCoding

end Papers.arxiv_2611_20987
