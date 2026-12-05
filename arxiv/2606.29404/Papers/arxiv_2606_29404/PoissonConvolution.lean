module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.Defs
public import Papers.arxiv_2606_29404.Potentials
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Poisson Convolution Algebra, Shift Derivations, and Superposition Principle

This module develops the algebraic and analytic theory of multivariate Poisson convolution,
iterated convolution powers, shift derivations, and multivariate Poisson series evaluation over
$\overline{\mathbb R}_+$ and $\mathbb C$ from `arXiv:2606.29404v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».multiChoose_mul_factorial`, `multiMultinomial_mul_prod_factorial`,
  `multiChoose_symm`, `sum_partition_tupleSubConfig`, `poissonFinConv_tupleConfig`,
  `poissonConv_tupleConfig`: multivariate binomial and multinomial identities and finite tuple
  partition representations.
* `Papers.«arxiv-2606.29404».poissonConv_comm`, `poissonConv_assoc`, `poissonConv_convOne`,
  `convOne_poissonConv`, `poissonConvPow_add`, `poissonConvPow_eq_poissonFinConv`,
  `poissonConvPow_eq_zero_of_card_lt`, `configPow_add_eq_poissonConv`,
  `poissonConv_const_one_alternatingSign`: algebraic laws of Poisson convolution, iterated powers,
  multivariate binomial expansion, and the convolution inverse of the constant unit function.
* `Papers.«arxiv-2606.29404».shiftDeriv_dirac_poissonConv`, `shiftDeriv_poissonConv`,
  `shiftDeriv_poissonFinConv`: first-order and higher-order Leibniz rules for shift derivations.
* `Papers.«arxiv-2606.29404».poissonEvalENNReal_genPoissonConv`,
  `poissonEvalENNReal_poissonConv`, `poissonEvalENNReal_poissonFinConv`,
  `poissonEval_genPoissonConv`, `poissonEval_poissonConv`, `poissonEval_poissonFinConv`,
  `norm_poissonEval_le`: multiplicative Poisson evaluation identities for generalized, binary,
  and finite convolutions.
* `Papers.«arxiv-2606.29404».poissonShiftENNReal_add`, `poissonEvalENNReal_add`,
  `poissonShift_add`, `poissonEval_add`, `poissonShiftENNReal_poissonFinConv`,
  `poissonShift_poissonFinConv`: superposition principle and shift-convolution homomorphisms.

## Source correspondence

* `arXiv:2606.29404v1`, Section 3 (`\label{sec:prelims-convolution-poisson}`): Subsections 3.1
  and 3.3, Equations `\label{eq:pi-z-g-ast-h}`, `\label{eq:pi-z-conv-g}`,
  `\label{eq:conv-g-generalised}`, `\label{eq:pi-z-conv-g-generalised}`, `\label{eq:D-g-ast-h}`,
  `\label{eq:D-conv-g}`, `\label{eq:Pi-z-semigroup}`, Lemma `\label{lem:pi-z-conv-g-generalised}`,
  Lemma `\label{lem:superposition-principle}`, and Section 4 (reciprocal of constant unit).
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### 1. Multivariate Binomial, Multinomial, and Tuple-Partition Identities -/

private lemma finsupp_sum_apply {ι X : Type*} (s : Finset ι) (f : ι → (X →₀ ℕ)) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma configCard_eq_zero {X : Type*} {n : X →₀ ℕ} : configCard n = 0 ↔ n = 0 := by
  rw [configCard_def, Finsupp.sum]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simp⟩
  ext x; by_cases hx : x ∈ n.support
  · exact Finset.sum_eq_zero_iff.mp h x hx
  · exact Finsupp.notMem_support_iff.mp hx

private lemma config_induction {X : Type*} {P : (X →₀ ℕ) → Prop} (h0 : P 0)
    (hadd : ∀ (x : X) (m : X →₀ ℕ), P m → P (diracConfig x + m)) (n : X →₀ ℕ) : P n := by
  suffices ∀ c : ℕ, ∀ m : X →₀ ℕ, configCard m = c → P m from this (configCard n) n rfl
  intro c; induction c with
  | zero => intro m hm; exact configCard_eq_zero.mp hm ▸ h0
  | succ c ih =>
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hxpos : 1 ≤ m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have heq : m = diracConfig x + (m - diracConfig x) := by
      ext y; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hxy : x = y
      · subst hxy; rw [diracConfig_apply_self]; lia
      · rw [diracConfig_apply_of_ne hxy]; lia
    have hcard : configCard (m - diracConfig x) = c := by
      rw [heq, configCard_add, configCard_diracConfig] at hm; lia
    exact heq ▸ hadd x (m - diracConfig x) (ih _ hcard)

private lemma configFactorial_prod_of_support_subset {X : Type*} {m : X →₀ ℕ} {s : Finset X}
    (hs : m.support ⊆ s) : configFactorial m = ∏ x ∈ s, (m x).factorial := by
  rw [configFactorial_def]
  exact Finsupp.prod_of_support_subset m hs (fun _ k ↦ k.factorial) (fun _ _ ↦ rfl)

private lemma configFactorial_diracConfig_add {X : Type*} (x : X) (m : X →₀ ℕ) :
    configFactorial (diracConfig x + m) = (m x + 1) * configFactorial m := by
  classical
  let s : Finset X := insert x m.support
  have hs1 : (diracConfig x + m).support ⊆ s := fun y hy ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · exact Finset.mem_insert_self x m.support
    · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr ?_)
      have h0 := Finsupp.mem_support_iff.mp hy
      rwa [Finsupp.add_apply, diracConfig_apply_of_ne hxy, zero_add] at h0
  rw [configFactorial_prod_of_support_subset hs1,
    configFactorial_prod_of_support_subset (Finset.subset_insert x m.support),
    ← Finset.mul_prod_erase s _ (Finset.mem_insert_self x m.support),
    ← Finset.mul_prod_erase s _ (Finset.mem_insert_self x m.support)]
  have hprod : ∏ y ∈ s.erase x, ((diracConfig x + m) y).factorial =
      ∏ y ∈ s.erase x, (m y).factorial := Finset.prod_congr rfl fun y hy ↦ by
    rw [Finsupp.add_apply, diracConfig_apply_of_ne (Finset.ne_of_mem_erase hy).symm, zero_add]
  rw [hprod, Finsupp.add_apply, diracConfig_apply_self, Nat.add_comm 1 (m x), Nat.factorial_succ]
  ring

/-- Multivariate binomial-factorial identity $\binom{\mathbf n}{\mathbf k} \mathbf k!
(\mathbf n - \mathbf k)! = \mathbf n!$ whenever $\mathbf k \le \mathbf n$. -/
theorem multiChoose_mul_factorial {X : Type*} {n k : X →₀ ℕ} (h : k ≤ n) :
    multiChoose n k * (configFactorial k * configFactorial (n - k)) = configFactorial n := by
  have hk_sub : k.support ⊆ n.support := fun x hx ↦ Finsupp.mem_support_iff.mpr
    (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)) (h x)))
  have hnk_sub : (n - k).support ⊆ n.support := fun x hx ↦ by
    have hne := Finsupp.mem_support_iff.mp hx; rw [Finsupp.tsub_apply] at hne
    exact Finsupp.mem_support_iff.mpr (by lia)
  simp only [multiChoose_def, h, ↓reduceIte]
  rw [configFactorial_prod_of_support_subset hk_sub,
    configFactorial_prod_of_support_subset hnk_sub, configFactorial_def, Finsupp.prod,
    Finsupp.prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Finsupp.tsub_apply, ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (h x)

/-- Multivariate binomial-factorial identity $\binom{\mathbf n}{\mathbf k} \mathbf k! \mathbf l! =
\mathbf n!$ whenever $\mathbf k + \mathbf l = \mathbf n$. -/
theorem multiChoose_mul_factorial_of_add {X : Type*} {n k l : X →₀ ℕ} (h : k + l = n) :
    multiChoose n k * (configFactorial k * configFactorial l) = configFactorial n := by
  have hle : k ≤ n := fun x ↦ by have hx := congrArg (· x) h; simp at hx; lia
  have hsub : n - k = l := by ext x; have hx := congrArg (· x) h; simp at hx ⊢; lia
  exact hsub ▸ multiChoose_mul_factorial hle

/-- Multivariate binomial-factorial identity for pairs in the Poisson antidiagonal. -/
theorem multiChoose_mul_factorial_of_mem_poissonAntidiag {X : Type*} {n : X →₀ ℕ}
    {kl : (X →₀ ℕ) × (X →₀ ℕ)} (h : kl ∈ poissonAntidiag n) :
    multiChoose n kl.1 * (configFactorial kl.1 * configFactorial kl.2) = configFactorial n :=
  multiChoose_mul_factorial_of_add (mem_poissonAntidiag.mp h)

/-- Symmetry $\binom{\mathbf n}{\mathbf k} = \binom{\mathbf n}{\mathbf l}$ of the multivariate
binomial coefficient whenever $\mathbf k + \mathbf l = \mathbf n$. -/
theorem multiChoose_symm {X : Type*} {n k l : X →₀ ℕ} (h : k + l = n) :
    multiChoose n k = multiChoose n l := by
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (configFactorial_pos k) (configFactorial_pos l)) ?_
  rw [multiChoose_mul_factorial_of_add h, mul_comm (configFactorial k),
    multiChoose_mul_factorial_of_add (add_comm l k ▸ h)]

/-- Multivariate multinomial-factorial identity $\binom{\mathbf n}{\mathbf k} \prod_{l \in L}
\mathbf k^{(l)}! = \mathbf n!$ whenever $\sum_{l \in L} \mathbf k^{(l)} = \mathbf n$. -/
theorem multiMultinomial_mul_prod_factorial {L X : Type*} [Fintype L] {n : X →₀ ℕ}
    {ks : L → (X →₀ ℕ)} (h : ∑ l : L, ks l = n) :
    multiMultinomial n ks * ∏ l : L, configFactorial (ks l) = configFactorial n := by
  have hsub : ∀ l : L, (ks l).support ⊆ n.support := fun l x hx ↦
    Finsupp.mem_support_iff.mpr fun hnx ↦ Finsupp.mem_support_iff.mp hx <| by
      have hs : ∑ l' : L, ks l' x = 0 := by rw [← finsupp_sum_apply, h, hnx]
      exact Finset.sum_eq_zero_iff.mp hs l (Finset.mem_univ l)
  have hprod_eq : (∏ x ∈ n.support, Nat.multinomial Finset.univ (fun l : L ↦ ks l x)) *
      ∏ l : L, configFactorial (ks l) = configFactorial n := by
    have hrew : ∏ l : L, configFactorial (ks l) =
        ∏ x ∈ n.support, ∏ l : L, (ks l x).factorial :=
      (Finset.prod_congr rfl fun l _ ↦
        configFactorial_prod_of_support_subset (hsub l)).trans Finset.prod_comm
    rw [hrew, ← Finset.prod_mul_distrib, configFactorial_def, Finsupp.prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [mul_comm, Nat.multinomial_spec, ← finsupp_sum_apply, h]
  simp only [multiMultinomial_def, h, ↓reduceIte]
  rw [← hprod_eq, Nat.mul_div_cancel _ (Finset.prod_pos fun l _ ↦ configFactorial_pos (ks l))]

@[simp]
private lemma multiMultinomial_zero {L X : Type*} [Fintype L] :
    multiMultinomial (0 : X →₀ ℕ) (0 : L → (X →₀ ℕ)) = 1 := by simp [multiMultinomial_def]

private lemma poissonFinAntidiag_zero {L X : Type*} [Fintype L] :
    poissonFinAntidiag L (0 : X →₀ ℕ) = {0} := by
  ext ks; simp only [mem_poissonFinAntidiag, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Finset.sum_const_zero⟩
  funext l; ext x
  have hx : ∑ l' : L, ks l' x = 0 := by rw [← finsupp_sum_apply, h]; rfl
  exact Finset.sum_eq_zero_iff.mp hx l (Finset.mem_univ l)

private lemma multiMultinomial_diracConfig_add {L X : Type*} [Fintype L] (x : X) (m : X →₀ ℕ)
    (ks : L → (X →₀ ℕ)) (hks : ∑ l : L, ks l = diracConfig x + m) :
    multiMultinomial (diracConfig x + m) ks =
      ∑ l₀ : L, @ite _ (diracConfig x ≤ ks l₀) (Classical.propDecidable _)
        (multiMultinomial m (@Function.update L _ (Classical.decEq L) ks l₀
          (ks l₀ - diracConfig x))) 0 := by
  classical
  let P : ℕ := ∏ l : L, configFactorial (ks l)
  have hP : 0 < P := Finset.prod_pos fun l _ ↦ configFactorial_pos (ks l)
  refine Nat.eq_of_mul_eq_mul_right hP ?_
  rw [multiMultinomial_mul_prod_factorial hks, Finset.sum_mul]
  have hterm : ∀ l₀ : L,
      (@ite _ (diracConfig x ≤ ks l₀) (Classical.propDecidable _)
        (multiMultinomial m (Function.update ks l₀ (ks l₀ - diracConfig x))) 0) * P =
        ks l₀ x * configFactorial m := by
    intro l₀; by_cases hle : diracConfig x ≤ ks l₀
    · simp only [hle, ↓reduceIte]
      let ks' := Function.update ks l₀ (ks l₀ - diracConfig x)
      have hadd : diracConfig x + (ks l₀ - diracConfig x) = ks l₀ := by
        ext y; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have := hle y; lia
      have hsum' : ∑ l : L, ks' l = m := add_left_cancel (a := diracConfig x) <| by
        rw [← Finset.add_sum_erase Finset.univ ks' (Finset.mem_univ l₀), ← add_assoc]
        have hup0 : ks' l₀ = ks l₀ - diracConfig x := Function.update_self l₀ _ ks
        have her : ∑ l ∈ Finset.univ.erase l₀, ks' l = ∑ l ∈ Finset.univ.erase l₀, ks l :=
          Finset.sum_congr rfl fun l hl ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hl) _ ks
        rw [hup0, hadd, her, Finset.add_sum_erase Finset.univ ks (Finset.mem_univ l₀), hks]
      have hfac : configFactorial (ks l₀) = ks l₀ x * configFactorial (ks' l₀) := by
        have hup0 : ks' l₀ = ks l₀ - diracConfig x := Function.update_self l₀ _ ks
        rw [hup0]; conv_lhs => rw [← hadd]
        rw [configFactorial_diracConfig_add, Finsupp.tsub_apply, diracConfig_apply_self]
        have hx1 : 1 ≤ ks l₀ x := by simpa using hle x
        congr 1; lia
      have hP_eq : P = ks l₀ x * ∏ l : L, configFactorial (ks' l) := by
        rw [show P = ∏ l : L, configFactorial (ks l) from rfl,
          ← Finset.mul_prod_erase Finset.univ (fun l ↦ configFactorial (ks l))
            (Finset.mem_univ l₀),
          ← Finset.mul_prod_erase Finset.univ (fun l ↦ configFactorial (ks' l))
            (Finset.mem_univ l₀), hfac, mul_assoc]
        congr 2; exact Finset.prod_congr rfl fun l hl ↦
          congrArg configFactorial (Function.update_of_ne (Finset.ne_of_mem_erase hl) _ ks).symm
      rw [hP_eq, ← mul_assoc, mul_comm (multiMultinomial m ks'), mul_assoc,
        multiMultinomial_mul_prod_factorial hsum']
    · simp only [hle, ↓reduceIte, zero_mul]
      have hx0 : ks l₀ x = 0 := by
        by_contra hne; refine hle fun y ↦ ?_
        by_cases hxy : x = y
        · subst hxy; rw [diracConfig_apply_self]; lia
        · rw [diracConfig_apply_of_ne hxy]; exact Nat.zero_le _
      rw [hx0, zero_mul]
  calc configFactorial (diracConfig x + m)
      = (1 + m x) * configFactorial m := by rw [configFactorial_diracConfig_add, Nat.add_comm]
    _ = (∑ l₀ : L, ks l₀ x) * configFactorial m := by
        rw [← finsupp_sum_apply, hks, Finsupp.add_apply, diracConfig_apply_self]
    _ = ∑ l₀ : L, ks l₀ x * configFactorial m := Finset.sum_mul _ _ _
    _ = _ := Finset.sum_congr rfl fun l₀ _ ↦ (hterm l₀).symm

private lemma sum_poissonFinAntidiag_diracConfig_add {L X R : Type*} [Fintype L] [Semiring R]
    (x : X) (m : X →₀ ℕ) (F : (L → (X →₀ ℕ)) → R) :
    ∑ ks ∈ poissonFinAntidiag L (diracConfig x + m),
        (multiMultinomial (diracConfig x + m) ks : R) * F ks =
      ∑ l₀ : L, ∑ ks' ∈ poissonFinAntidiag L m, (multiMultinomial m ks' : R) *
        F (@Function.update L _ (Classical.decEq L) ks' l₀ (diracConfig x + ks' l₀)) := by
  classical
  have hstep : ∀ ks ∈ poissonFinAntidiag L (diracConfig x + m),
      (multiMultinomial (diracConfig x + m) ks : R) * F ks =
        ∑ l₀ : L, if diracConfig x ≤ ks l₀ then
          (multiMultinomial m (Function.update ks l₀ (ks l₀ - diracConfig x)) : R) * F ks else 0 :=
    fun ks hks ↦ by
      rw [multiMultinomial_diracConfig_add x m ks (mem_poissonFinAntidiag.mp hks),
        Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun ks' _ ↦ Function.update ks' l₀ (diracConfig x + ks' l₀)) ?_ ?_ ?_ ?_
  · intro ks' hks'; simp only [Finset.mem_filter, mem_poissonFinAntidiag]
    refine ⟨?_, by rw [Function.update_self]; exact le_self_add⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀), Function.update_self, add_assoc]
    have her : ∑ l ∈ Finset.univ.erase l₀, Function.update ks' l₀ (diracConfig x + ks' l₀) l =
        ∑ l ∈ Finset.univ.erase l₀, ks' l :=
      Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
    rw [her, Finset.add_sum_erase Finset.univ ks' (Finset.mem_univ l₀),
      mem_poissonFinAntidiag.mp hks']
  · intro ks₁ _ ks₂ _ heq; funext l
    by_cases hll : l = l₀
    · subst hll; simpa using congrFun heq l
    · simpa [hll] using congrFun heq l
  · intro ks hks; simp only [Finset.mem_filter, mem_poissonFinAntidiag] at hks
    let ks' := Function.update ks l₀ (ks l₀ - diracConfig x)
    have hadd : diracConfig x + (ks l₀ - diracConfig x) = ks l₀ := by
      ext y; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have := hks.2 y; lia
    refine ⟨ks', mem_poissonFinAntidiag.mpr (add_left_cancel (a := diracConfig x) ?_), ?_⟩
    · rw [← Finset.add_sum_erase Finset.univ ks' (Finset.mem_univ l₀), ← add_assoc]
      have hup0 : ks' l₀ = ks l₀ - diracConfig x := Function.update_self l₀ _ ks
      have her : ∑ l ∈ Finset.univ.erase l₀, ks' l = ∑ l ∈ Finset.univ.erase l₀, ks l :=
        Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ ks
      rw [hup0, hadd, her, Finset.add_sum_erase Finset.univ ks (Finset.mem_univ l₀), hks.1]
    · funext l; by_cases hll : l = l₀ <;> simp [ks', hll, hadd]
  · intro ks' _; congr 3; funext l; by_cases hll : l = l₀
    · subst hll; simp only [Function.update_self]; ext y; simp
    · simp [hll]

private lemma multiMultinomial_bool_eq_multiChoose {X : Type*} {n : X →₀ ℕ}
    {ks : Bool → (X →₀ ℕ)} (h : ∑ b : Bool, ks b = n) :
    multiMultinomial n ks = multiChoose n (ks true) := by
  have hadd : ks true + ks false = n := by rwa [Fintype.sum_bool] at h
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (configFactorial_pos (ks true)) (configFactorial_pos (ks false))) ?_
  rw [multiChoose_mul_factorial_of_add hadd, ← Fintype.prod_bool (fun b ↦ configFactorial (ks b)),
    multiMultinomial_mul_prod_factorial h]

private lemma sum_poissonFinAntidiag_bool {X R : Type*} [Semiring R] (n : X →₀ ℕ)
    (F : (Bool → (X →₀ ℕ)) → R) :
    ∑ ks ∈ poissonFinAntidiag Bool n, (multiMultinomial n ks : R) * F ks =
      ∑ kl ∈ poissonAntidiag n, (multiChoose n kl.1 : R) * F (fun b ↦ cond b kl.1 kl.2) := by
  refine Finset.sum_bij (fun ks _ ↦ (ks true, ks false)) ?_ ?_ ?_ ?_
  · intro ks hks; have h := mem_poissonFinAntidiag.mp hks
    rw [Fintype.sum_bool] at h; exact mem_poissonAntidiag.mpr h
  · intro ks₁ _ ks₂ _ heq; funext b; cases b
    · exact (Prod.mk.inj heq).2
    · exact (Prod.mk.inj heq).1
  · intro kl hkl; refine ⟨fun b ↦ cond b kl.1 kl.2, ?_, rfl⟩
    rw [mem_poissonFinAntidiag, Fintype.sum_bool]; exact mem_poissonAntidiag.mp hkl
  · intro ks hks; rw [multiMultinomial_bool_eq_multiChoose (mem_poissonFinAntidiag.mp hks)]
    congr 2; funext b; cases b <;> rfl

private lemma poissonConv_eq_poissonFinConv_bool {X R : Type*} [CommSemiring R]
    (g h : (X →₀ ℕ) → R) :
    poissonConv g h = poissonFinConv (fun b : Bool ↦ cond b g h) := by
  ext n; rw [poissonFinConv_apply, sum_poissonFinAntidiag_bool, poissonConv_apply]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [Fintype.prod_bool]; dsimp only [cond]; ring

private lemma sum_poissonAntidiag_diracConfig_add {X R : Type*} [Semiring R] (x : X)
    (m : X →₀ ℕ) (F : (X →₀ ℕ) → (X →₀ ℕ) → R) :
    ∑ kl ∈ poissonAntidiag (diracConfig x + m),
        (multiChoose (diracConfig x + m) kl.1 : R) * F kl.1 kl.2 =
      (∑ kl ∈ poissonAntidiag m, (multiChoose m kl.1 : R) * F (diracConfig x + kl.1) kl.2) +
        ∑ kl ∈ poissonAntidiag m, (multiChoose m kl.1 : R) * F kl.1 (diracConfig x + kl.2) := by
  have h := sum_poissonFinAntidiag_diracConfig_add (L := Bool) x m
    (fun ks ↦ F (ks true) (ks false))
  rw [sum_poissonFinAntidiag_bool, Fintype.sum_bool] at h
  dsimp only [cond] at h; rw [h]; congr 1
  · rw [sum_poissonFinAntidiag_bool]; refine Finset.sum_congr rfl fun kl _ ↦ ?_; congr 1; simp
  · rw [sum_poissonFinAntidiag_bool]; refine Finset.sum_congr rfl fun kl _ ↦ ?_; congr 1; simp

private lemma sum_partition_fin {L X R : Type*} [Fintype L] [Semiring R] (m : ℕ)
    (xs : Fin m → X) (f : (L → (X →₀ ℕ)) → R) :
    ∑ p : Fin m → L, f (fun l ↦ tupleSubConfig xs
        (@Finset.filter (Fin m) (fun j ↦ p j = l) (Classical.decPred _) Finset.univ)) =
      ∑ ks ∈ poissonFinAntidiag L (tupleConfig xs),
        (multiMultinomial (tupleConfig xs) ks : R) * f ks := by
  classical
  induction m generalizing f with
  | zero =>
    have htc : tupleConfig xs = 0 := by rw [tupleConfig_def]; simp
    rw [htc, poissonFinAntidiag_zero, Finset.sum_singleton, multiMultinomial_zero, Nat.cast_one,
      one_mul, Fintype.sum_unique]
    congr 1; funext l; simp [tupleSubConfig_def]
  | succ m ih =>
    have htc : tupleConfig xs = diracConfig (xs 0) + tupleConfig (xs ∘ Fin.succ) := by
      rw [tupleConfig_def, Fin.sum_univ_succ, ← tupleConfig_def]; rfl
    rw [htc, sum_poissonFinAntidiag_diracConfig_add,
      ← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ L))
        (fun q ↦ f (fun l ↦ tupleSubConfig xs
          (Finset.univ.filter fun j ↦ @Fin.cons m (fun _ ↦ L) q.1 q.2 j = l)))
        (fun p ↦ f (fun l ↦ tupleSubConfig xs (Finset.univ.filter fun j ↦ p j = l)))
        (fun _ ↦ by congr 1),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
    rw [← ih (xs ∘ Fin.succ)]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    congr 1; funext l
    simp only [tupleSubConfig_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Function.comp_apply]
    by_cases hll : l = l₀
    · subst hll; simp
    · have hne : l₀ ≠ l := Ne.symm hll; simp [hll, hne]

/-- Grouping finite $L$-indexed partitions of an index type $J$ by sub-configuration yields the
multivariate multinomial sum over the $L$-fold antidiagonal of the tuple configuration. -/
theorem sum_partition_tupleSubConfig {J L X R : Type*} [Fintype J] [Fintype L] [Semiring R]
    (xs : J → X) (f : (L → (X →₀ ℕ)) → R) :
    (@Finset.univ (J → L) (@Pi.instFintype J (fun _ ↦ L) (Classical.decEq J) _ _)).sum
        (fun p ↦ f (fun l ↦ tupleSubConfig xs
          (@Finset.filter J (fun j ↦ p j = l) (Classical.decPred _) Finset.univ))) =
      ∑ ks ∈ poissonFinAntidiag L (tupleConfig xs),
        (multiMultinomial (tupleConfig xs) ks : R) * f ks := by
  classical
  let eJ := Fintype.equivFin J
  have htc : tupleConfig xs = tupleConfig (xs ∘ eJ.symm) := by
    rw [tupleConfig_def, tupleConfig_def]; exact Fintype.sum_equiv eJ _ _ fun _ ↦ by simp
  rw [htc, ← sum_partition_fin (Fintype.card J) (xs ∘ eJ.symm) f]
  let ep : (J → L) ≃ (Fin (Fintype.card J) → L) := Equiv.piCongrLeft' (fun _ ↦ L) eJ
  have heq : (@Finset.univ (J → L) (@Pi.instFintype J (fun _ ↦ L) (Classical.decEq J) _ _)) =
      Finset.univ := congrArg (@Finset.univ (J → L)) (Subsingleton.elim _ _)
  rw [heq]; refine Fintype.sum_equiv ep _ _ fun p ↦ ?_
  congr 1; funext l; simp only [tupleSubConfig_def, Finset.sum_filter]
  exact Fintype.sum_equiv eJ _ _ fun j ↦ by
    have hj : ep p (eJ j) = p j := by simp [ep]
    simp [hj]

/-- Tuple-partition representation of the finite $L$-fold Poisson convolution evaluated on a
finitely indexed particle tuple $\mathbf x \in \mathbb X^J$. -/
theorem poissonFinConv_tupleConfig {J L X R : Type*} [Fintype J] [Fintype L] [CommSemiring R]
    (gs : L → (X →₀ ℕ) → R) (xs : J → X) :
    poissonFinConv gs (tupleConfig xs) =
      (@Finset.univ (J → L) (@Pi.instFintype J (fun _ ↦ L) (Classical.decEq J) _ _)).sum
        (fun p ↦ ∏ l : L, gs l (tupleSubConfig xs
          (@Finset.filter J (fun j ↦ p j = l) (Classical.decPred _) Finset.univ))) := by
  rw [poissonFinConv_apply, ← sum_partition_tupleSubConfig xs (fun ks ↦ ∏ l : L, gs l (ks l))]

/-- Subset-complement representation of the binary Poisson convolution evaluated on a finitely
indexed particle tuple $\mathbf x \in \mathbb X^J$. -/
theorem poissonConv_tupleConfig {J X R : Type*} [Fintype J] [Semiring R]
    (g h : (X →₀ ℕ) → R) (xs : J → X) :
    poissonConv g h (tupleConfig xs) =
      ∑ K ∈ (Finset.univ : Finset J).powerset,
        g (tupleSubConfig xs K) *
          h (tupleSubConfig xs
            (@SDiff.sdiff (Finset J) (@Finset.instSDiff J (Classical.decEq J))
              Finset.univ K)) := by
  classical
  have hpart := sum_partition_tupleSubConfig (L := Bool) xs (fun ks ↦ g (ks true) * h (ks false))
  rw [sum_poissonFinAntidiag_bool] at hpart; dsimp only [cond] at hpart
  simp_rw [← mul_assoc] at hpart; rw [poissonConv_apply, ← hpart]
  have heq : (@Finset.univ (J → Bool) (@Pi.instFintype J (fun _ ↦ Bool) (Classical.decEq J) _ _)) =
      Finset.univ := congrArg (@Finset.univ (J → Bool)) (Subsingleton.elim _ _)
  rw [heq]
  refine Finset.sum_bij (fun (p : J → Bool) _ ↦ Finset.univ.filter fun j ↦ p j = true)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
  · intro p₁ _ p₂ _ h12; funext j
    have hj := Finset.ext_iff.mp h12 j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases hp₁ : p₁ j <;> cases hp₂ : p₂ j <;> simp_all
  · intro K _; exact ⟨fun j ↦ decide (j ∈ K), Finset.mem_univ _, by ext j; simp⟩
  · intro p _; congr 2
    · congr 1; ext j; simp
    · congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      cases p j <;> simp

/-! ### 2. Algebraic Laws of Poisson Convolution and Convolution Powers -/

/-- Value of a binary Poisson convolution at the empty configuration $0$. -/
@[simp]
theorem poissonConv_apply_zero {X R : Type*} [Semiring R] (g h : (X →₀ ℕ) → R) :
    poissonConv g h 0 = g 0 * h 0 := by
  rw [poissonConv_apply, poissonAntidiag_zero, Finset.sum_singleton, multiChoose_zero_right,
    Nat.cast_one, one_mul]

/-- Commutativity of binary Poisson convolution over a commutative semiring. -/
theorem poissonConv_comm {X R : Type*} [CommSemiring R] (g h : (X →₀ ℕ) → R) :
    poissonConv g h = poissonConv h g := by
  ext n; rw [poissonConv_apply, poissonConv_apply]
  refine Finset.sum_bij (fun kl _ ↦ (kl.2, kl.1))
    (fun kl hkl ↦ mem_poissonAntidiag.mpr (add_comm kl.1 kl.2 ▸ mem_poissonAntidiag.mp hkl))
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun ⟨a, b⟩ hab ↦ ⟨(b, a),
      mem_poissonAntidiag.mpr (add_comm a b ▸ mem_poissonAntidiag.mp hab), rfl⟩)
    fun kl hkl ↦ by rw [multiChoose_symm (mem_poissonAntidiag.mp hkl)]; ring

private lemma multiChoose_assoc {X : Type*} {n i j l : X →₀ ℕ} (hn : i + j + l = n) :
    multiChoose n (i + j) * multiChoose (i + j) i =
      multiChoose n i * multiChoose (j + l) j := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos
    (Nat.mul_pos (configFactorial_pos i) (configFactorial_pos j)) (configFactorial_pos l)) ?_
  calc multiChoose n (i + j) * multiChoose (i + j) i *
          (configFactorial i * configFactorial j * configFactorial l)
      = multiChoose n (i + j) *
          ((multiChoose (i + j) i * (configFactorial i * configFactorial j)) *
            configFactorial l) := by ring
    _ = configFactorial n := by
        rw [multiChoose_mul_factorial_of_add rfl, multiChoose_mul_factorial_of_add hn]
    _ = multiChoose n i * (configFactorial i *
          (multiChoose (j + l) j * (configFactorial j * configFactorial l))) := by
        rw [multiChoose_mul_factorial_of_add rfl,
          multiChoose_mul_factorial_of_add (by rw [← add_assoc, hn])]
    _ = multiChoose n i * multiChoose (j + l) j *
          (configFactorial i * configFactorial j * configFactorial l) := by ring

/-- Associativity of binary Poisson convolution over any semiring. -/
theorem poissonConv_assoc {X R : Type*} [Semiring R] (f g h : (X →₀ ℕ) → R) :
    poissonConv (poissonConv f g) h = poissonConv f (poissonConv g h) := by
  ext n; simp only [poissonConv_apply]
  have hlhs : ∑ kl ∈ poissonAntidiag n, (multiChoose n kl.1 : R) *
        (∑ ij ∈ poissonAntidiag kl.1, (multiChoose kl.1 ij.1 : R) * f ij.1 * g ij.2) * h kl.2 =
      ∑ p ∈ (poissonAntidiag n).sigma (fun kl ↦ poissonAntidiag kl.1),
        ((multiChoose n p.1.1 * multiChoose p.1.1 p.2.1 : ℕ) : R) *
          (f p.2.1 * g p.2.2 * h p.1.2) := by
    have h1 : ∀ kl ∈ poissonAntidiag n, (multiChoose n kl.1 : R) *
          (∑ ij ∈ poissonAntidiag kl.1, (multiChoose kl.1 ij.1 : R) * f ij.1 * g ij.2) * h kl.2 =
        ∑ ij ∈ poissonAntidiag kl.1,
          ((multiChoose n kl.1 * multiChoose kl.1 ij.1 : ℕ) : R) *
            (f ij.1 * g ij.2 * h kl.2) := fun kl _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ij _ ↦ by rw [Nat.cast_mul]; simp only [mul_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
  have hrhs : ∑ im ∈ poissonAntidiag n, (multiChoose n im.1 : R) * f im.1 *
        (∑ jl ∈ poissonAntidiag im.2, (multiChoose im.2 jl.1 : R) * g jl.1 * h jl.2) =
      ∑ q ∈ (poissonAntidiag n).sigma (fun im ↦ poissonAntidiag im.2),
        ((multiChoose n q.1.1 * multiChoose q.1.2 q.2.1 : ℕ) : R) *
          (f q.1.1 * g q.2.1 * h q.2.2) := by
    have h2 : ∀ im ∈ poissonAntidiag n, (multiChoose n im.1 : R) * f im.1 *
          (∑ jl ∈ poissonAntidiag im.2, (multiChoose im.2 jl.1 : R) * g jl.1 * h jl.2) =
        ∑ jl ∈ poissonAntidiag im.2,
          ((multiChoose n im.1 * multiChoose im.2 jl.1 : ℕ) : R) *
            (f im.1 * g jl.1 * h jl.2) := fun im _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jl _ ↦ ?_
      simp only [Nat.cast_mul, mul_assoc]; congr 1
      rw [← mul_assoc (f im.1), ← (Nat.cast_commute (multiChoose im.2 jl.1) (f im.1)).eq,
        mul_assoc]
    rw [Finset.sum_congr rfl h2, Finset.sum_sigma']
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨(p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, l⟩, ⟨i, j⟩⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 : k + l = n := mem_poissonAntidiag.mp hp1
    have h2 : i + j = k := mem_poissonAntidiag.mp hp2
    exact Finset.mem_sigma.mpr ⟨mem_poissonAntidiag.mpr (by rw [← add_assoc, h2, h1]),
      mem_poissonAntidiag.mpr rfl⟩
  · rintro ⟨⟨k₁, l₁⟩, ⟨i₁, j₁⟩⟩ hp₁ ⟨⟨k₂, l₂⟩, ⟨i₂, j₂⟩⟩ hp₂ heq
    have h1 : i₁ + j₁ = k₁ := mem_poissonAntidiag.mp (Finset.mem_sigma.mp hp₁).2
    have h2 : i₂ + j₂ = k₂ := mem_poissonAntidiag.mp (Finset.mem_sigma.mp hp₂).2
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
    rcases heq with ⟨⟨rfl, _⟩, ⟨rfl, rfl⟩⟩; rw [← h1, ← h2]
  · rintro ⟨⟨i, m⟩, ⟨j, l⟩⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    have h1 : i + m = n := mem_poissonAntidiag.mp hq1
    have h2 : j + l = m := mem_poissonAntidiag.mp hq2
    exact ⟨⟨(i + j, l), (i, j)⟩, Finset.mem_sigma.mpr
      ⟨mem_poissonAntidiag.mpr (by rw [add_assoc, h2, h1]), mem_poissonAntidiag.mpr rfl⟩,
      by simp [h2]⟩
  · rintro ⟨⟨k, l⟩, ⟨i, j⟩⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 : k + l = n := mem_poissonAntidiag.mp hp1
    have h2 : i + j = k := mem_poissonAntidiag.mp hp2
    dsimp only; subst h2; rw [multiChoose_assoc h1]

/-- Right convolution identity $g \ast 1_\ast = g$. -/
@[simp]
theorem poissonConv_convOne {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) :
    poissonConv g convOne = g := by
  ext n; rw [poissonConv_apply, Finset.sum_eq_single (n, 0)]
  · rw [multiChoose_self, Nat.cast_one, one_mul, convOne_zero, mul_one]
  · intro kl hkl hne
    have hl : kl.2 ≠ 0 := fun hl0 ↦ hne <| Prod.ext
      (by have h := mem_poissonAntidiag.mp hkl; rwa [hl0, add_zero] at h) hl0
    rw [convOne_of_ne_zero hl, mul_zero]
  · exact fun hn ↦ absurd (mem_poissonAntidiag.mpr (add_zero n)) hn

/-- Left convolution identity $1_\ast \ast g = g$. -/
@[simp]
theorem convOne_poissonConv {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) :
    poissonConv convOne g = g := by
  ext n; rw [poissonConv_apply, Finset.sum_eq_single (0, n)]
  · rw [multiChoose_zero_right, Nat.cast_one, one_mul, convOne_zero, one_mul]
  · intro kl hkl hne
    have hk : kl.1 ≠ 0 := fun hk0 ↦ hne <| Prod.ext hk0
      (by have h := mem_poissonAntidiag.mp hkl; rwa [hk0, zero_add] at h)
    rw [convOne_of_ne_zero hk, mul_zero, zero_mul]
  · exact fun hn ↦ absurd (mem_poissonAntidiag.mpr (zero_add n)) hn

/-- Right additivity of binary Poisson convolution. -/
theorem poissonConv_add {X R : Type*} [Semiring R] (g h₁ h₂ : (X →₀ ℕ) → R) :
    poissonConv g (h₁ + h₂) = poissonConv g h₁ + poissonConv g h₂ := by
  ext n; simp only [poissonConv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left additivity of binary Poisson convolution. -/
theorem add_poissonConv {X R : Type*} [Semiring R] (g₁ g₂ h : (X →₀ ℕ) → R) :
    poissonConv (g₁ + g₂) h = poissonConv g₁ h + poissonConv g₂ h := by
  ext n; simp only [poissonConv_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Right zero annihilation $g \ast 0 = 0$ for binary Poisson convolution. -/
@[simp]
theorem poissonConv_zero {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) :
    poissonConv g 0 = 0 := by ext n; simp [poissonConv_apply]

/-- Left zero annihilation $0 \ast g = 0$ for binary Poisson convolution. -/
@[simp]
theorem zero_poissonConv {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) :
    poissonConv 0 g = 0 := by ext n; simp [poissonConv_apply]

/-- Left constant-factor homogeneity of binary Poisson convolution over any semiring. -/
theorem const_mul_poissonConv {X R : Type*} [Semiring R] (c : R) (g h : (X →₀ ℕ) → R)
    (n : X →₀ ℕ) : poissonConv (fun k ↦ c * g k) h n = c * poissonConv g h n := by
  rw [poissonConv_apply, poissonConv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [← mul_assoc (multiChoose n kl.1 : R) c, (Nat.cast_commute (multiChoose n kl.1) c).eq]
  simp only [mul_assoc]

/-- Right constant-factor homogeneity of binary Poisson convolution over any semiring. -/
theorem poissonConv_mul_const {X R : Type*} [Semiring R] (g h : (X →₀ ℕ) → R) (c : R)
    (n : X →₀ ℕ) : poissonConv g (fun l ↦ h l * c) n = poissonConv g h n * c := by
  rw [poissonConv_apply, poissonConv_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]

/-- Left scalar linearity of binary Poisson convolution over a commutative semiring. -/
theorem smul_poissonConv {X R : Type*} [CommSemiring R] (c : R) (g h : (X →₀ ℕ) → R) :
    poissonConv (c • g) h = c • poissonConv g h := by
  ext n; exact const_mul_poissonConv c g h n

/-- Right scalar linearity of binary Poisson convolution over a commutative semiring. -/
theorem poissonConv_smul {X R : Type*} [CommSemiring R] (c : R) (g h : (X →₀ ℕ) → R) :
    poissonConv g (c • h) = c • poissonConv g h := by
  rw [poissonConv_comm, smul_poissonConv, poissonConv_comm]

/-- First convolution power $g^{\ast 1} = g$. -/
theorem poissonConvPow_one {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) :
    poissonConvPow g 1 = g := by
  rw [poissonConvPow_succ, poissonConvPow_zero, convOne_poissonConv]

/-- Addition law $g^{\ast (a + b)} = g^{\ast a} \ast g^{\ast b}$ for iterated convolution powers. -/
theorem poissonConvPow_add {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) (a b : ℕ) :
    poissonConvPow g (a + b) = poissonConv (poissonConvPow g a) (poissonConvPow g b) := by
  induction b with
  | zero => rw [Nat.add_zero, poissonConvPow_zero, poissonConv_convOne]
  | succ b ih =>
    rw [Nat.add_succ, poissonConvPow_succ, ih, poissonConv_assoc, ← poissonConvPow_succ]

private lemma poissonFinConv_equiv {L L' X R : Type*} [Fintype L] [Fintype L'] [CommSemiring R]
    (e : L ≃ L') (gs : L' → (X →₀ ℕ) → R) :
    poissonFinConv (fun l ↦ gs (e l)) = poissonFinConv gs := by
  ext n; rw [poissonFinConv_apply, poissonFinConv_apply]
  refine Finset.sum_bij (fun ks _ l' ↦ ks (e.symm l')) ?_ ?_ ?_ ?_
  · intro ks hks; rw [mem_poissonFinAntidiag, Fintype.sum_equiv e.symm _ ks fun _ ↦ rfl]
    exact mem_poissonFinAntidiag.mp hks
  · intro ks₁ _ ks₂ _ heq; funext l; simpa using congrFun heq (e l)
  · intro ks' hks'; refine ⟨fun l ↦ ks' (e l), ?_, by funext l'; simp⟩
    rw [mem_poissonFinAntidiag, Fintype.sum_equiv e _ ks' fun _ ↦ rfl]
    exact mem_poissonFinAntidiag.mp hks'
  · intro ks hks
    have hsum1 := mem_poissonFinAntidiag.mp hks
    have hsum2 : ∑ l' : L', ks (e.symm l') = n := by
      rwa [Fintype.sum_equiv e.symm _ ks fun _ ↦ rfl]
    have hmult : multiMultinomial n ks = multiMultinomial n (fun l' ↦ ks (e.symm l')) := by
      have hp : ∏ l' : L', configFactorial (ks (e.symm l')) = ∏ l : L, configFactorial (ks l) :=
        Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
      have hpos : 0 < ∏ l : L, configFactorial (ks l) :=
        Finset.prod_pos fun l _ ↦ configFactorial_pos (ks l)
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      rw [multiMultinomial_mul_prod_factorial hsum1, ← hp,
        multiMultinomial_mul_prod_factorial hsum2]
    rw [hmult]; congr 1
    exact Fintype.prod_equiv e (fun l ↦ gs (e l) (ks l))
      (fun l' ↦ gs l' (ks (e.symm l'))) fun l ↦ by simp

/-- Finite $L$-fold convolution of a constant factor $g$ equals the $|L|$-th convolution power
$g^{\ast |L|}$. -/
theorem poissonConvPow_eq_poissonFinConv {L X R : Type*} [Fintype L] [CommSemiring R]
    (g : (X →₀ ℕ) → R) :
    poissonFinConv (fun _ : L ↦ g) = poissonConvPow g (Fintype.card L) := by
  have hfin : ∀ m : ℕ, poissonFinConv (fun _ : Fin m ↦ g) = poissonConvPow g m := by
    intro m; induction m with
    | zero =>
      ext n; rw [poissonFinConv_apply, poissonConvPow_zero]
      by_cases hn : n = 0
      · subst hn; rw [poissonFinAntidiag_zero, Finset.sum_singleton, multiMultinomial_zero,
          Nat.cast_one, one_mul, Finset.prod_eq_one fun i _ ↦ Fin.elim0 i, convOne_zero]
      · rw [convOne_of_ne_zero hn]; refine Finset.sum_eq_zero fun ks hks ↦ absurd ?_ hn
        have h := mem_poissonFinAntidiag.mp hks; simp at h; exact h.symm
    | succ m ih =>
      ext n; rw [poissonConvPow_succ, ← ih, poissonFinConv_apply, poissonConv_apply]
      have hrhs : ∑ kl ∈ poissonAntidiag n,
          (multiChoose n kl.1 : R) * poissonFinConv (fun _ : Fin m ↦ g) kl.1 * g kl.2 =
          ∑ p ∈ (poissonAntidiag n).sigma (fun kl ↦ poissonFinAntidiag (Fin m) kl.1),
            ((multiChoose n p.1.1 * multiMultinomial p.1.1 p.2 : ℕ) : R) *
              ((∏ i : Fin m, g (p.2 i)) * g p.1.2) := by
        have h1 : ∀ kl ∈ poissonAntidiag n,
            (multiChoose n kl.1 : R) * poissonFinConv (fun _ : Fin m ↦ g) kl.1 * g kl.2 =
              ∑ ks' ∈ poissonFinAntidiag (Fin m) kl.1,
                ((multiChoose n kl.1 * multiMultinomial kl.1 ks' : ℕ) : R) *
                  ((∏ i : Fin m, g (ks' i)) * g kl.2) := fun kl _ ↦ by
          rw [poissonFinConv_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
      rw [hrhs]
      refine Finset.sum_bij
        (fun ks _ ↦ ⟨(∑ i : Fin m, ks i.succ, ks 0), fun i : Fin m ↦ ks i.succ⟩) ?_ ?_ ?_ ?_
      · intro ks hks; have h := mem_poissonFinAntidiag.mp hks
        rw [Fin.sum_univ_succ, add_comm] at h
        exact Finset.mem_sigma.mpr ⟨mem_poissonAntidiag.mpr h, mem_poissonFinAntidiag.mpr rfl⟩
      · intro ks₁ _ ks₂ _ heq
        simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
        funext i; exact Fin.cases heq.1.2 (fun j ↦ congrFun heq.2 j) i
      · rintro ⟨⟨k, k₀⟩, ks'⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        have h1 := mem_poissonAntidiag.mp hp1; have h2 := mem_poissonFinAntidiag.mp hp2
        refine ⟨Fin.cons k₀ ks', ?_, by simp [h2]⟩
        rw [mem_poissonFinAntidiag, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]; rw [h2, add_comm, h1]
      · intro ks hks
        have hsum := mem_poissonFinAntidiag.mp hks
        have hadd : (∑ i : Fin m, ks i.succ) + ks 0 = n := by
          rwa [Fin.sum_univ_succ, add_comm] at hsum
        have hmult : multiMultinomial n ks = multiChoose n (∑ i : Fin m, ks i.succ) *
            multiMultinomial (∑ i : Fin m, ks i.succ) (fun i : Fin m ↦ ks i.succ) := by
          have hpos : 0 < ∏ i : Fin (m + 1), configFactorial (ks i) :=
            Finset.prod_pos fun i _ ↦ configFactorial_pos (ks i)
          refine Nat.eq_of_mul_eq_mul_right hpos ?_
          rw [multiMultinomial_mul_prod_factorial hsum, Fin.prod_univ_succ]; symm
          calc multiChoose n (∑ i : Fin m, ks i.succ) *
                  multiMultinomial (∑ i : Fin m, ks i.succ) (fun i : Fin m ↦ ks i.succ) *
                  (configFactorial (ks 0) * ∏ i : Fin m, configFactorial (ks i.succ))
              = multiChoose n (∑ i : Fin m, ks i.succ) *
                  ((multiMultinomial (∑ i : Fin m, ks i.succ) (fun i : Fin m ↦ ks i.succ) *
                    ∏ i : Fin m, configFactorial (ks i.succ)) * configFactorial (ks 0)) := by ring
            _ = configFactorial n := by
                rw [multiMultinomial_mul_prod_factorial rfl, multiChoose_mul_factorial_of_add hadd]
        rw [hmult, Fin.prod_univ_succ]; ring
  rw [← hfin (Fintype.card L)]; exact poissonFinConv_equiv (Fintype.equivFin L) (fun _ ↦ g)

/-- Support truncation of convolution powers: if $g(0) = 0$ and $|\mathbf n| < m$, then
$g^{\ast m}(\mathbf n) = 0$. -/
theorem poissonConvPow_eq_zero_of_card_lt {X R : Type*} [Semiring R] {g : (X →₀ ℕ) → R}
    (hg : g 0 = 0) {m : ℕ} {n : X →₀ ℕ} (hmn : configCard n < m) :
    poissonConvPow g m n = 0 := by
  induction m generalizing n with
  | zero => lia
  | succ m ih =>
    rw [poissonConvPow_succ, poissonConv_apply]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    by_cases hl0 : kl.2 = 0
    · rw [hl0, hg, mul_zero]
    · have hlpos : 1 ≤ configCard kl.2 := by have hne := mt configCard_eq_zero.mp hl0; lia
      have hcard : configCard kl.1 + configCard kl.2 = configCard n := by
        rw [← configCard_add, mem_poissonAntidiag.mp hkl]
      rw [ih (by lia), mul_zero, zero_mul]

/-! ### 3. Shift Derivation Leibniz Rules and Multivariate Binomial Expansion -/

/-- First-order Leibniz rule $D^x (g \ast h) = (D^x g) \ast h + g \ast (D^x h)$ for a single-site
shift derivation. -/
theorem shiftDeriv_dirac_poissonConv {X R : Type*} [Semiring R] (x : X) (g h : (X →₀ ℕ) → R) :
    shiftDeriv (diracConfig x) (poissonConv g h) =
      poissonConv (shiftDeriv (diracConfig x) g) h +
        poissonConv g (shiftDeriv (diracConfig x) h) := by
  ext n; simp only [shiftDeriv_apply, Pi.add_apply, poissonConv_apply, mul_assoc]
  exact sum_poissonAntidiag_diracConfig_add x n (fun k l ↦ g k * h l)

/-- Higher-order Leibniz rule for a shift derivation $D^{\mathbf m}$ of a binary Poisson
convolution $g \ast h$. -/
theorem shiftDeriv_poissonConv {X R : Type*} [Semiring R] (m : X →₀ ℕ) (g h : (X →₀ ℕ) → R)
    (n : X →₀ ℕ) :
    shiftDeriv m (poissonConv g h) n =
      ∑ kl ∈ poissonAntidiag m,
        (multiChoose m kl.1 : R) * poissonConv (shiftDeriv kl.1 g) (shiftDeriv kl.2 h) n := by
  induction m using config_induction generalizing n with
  | h0 => simp [poissonAntidiag_zero]
  | hadd x m' ih =>
    rw [shiftDeriv_add, shiftDeriv_apply, ih (diracConfig x + n),
      sum_poissonAntidiag_diracConfig_add x m'
        (fun k l ↦ poissonConv (shiftDeriv k g) (shiftDeriv l h) n)]
    have hsplit : ∀ kl ∈ poissonAntidiag m',
        (multiChoose m' kl.1 : R) *
            poissonConv (shiftDeriv kl.1 g) (shiftDeriv kl.2 h) (diracConfig x + n) =
          (multiChoose m' kl.1 : R) *
              poissonConv (shiftDeriv (diracConfig x + kl.1) g) (shiftDeriv kl.2 h) n +
            (multiChoose m' kl.1 : R) *
              poissonConv (shiftDeriv kl.1 g) (shiftDeriv (diracConfig x + kl.2) h) n := by
      intro kl _
      have hd := congrFun (shiftDeriv_dirac_poissonConv x (shiftDeriv kl.1 g)
        (shiftDeriv kl.2 h)) n
      simp only [shiftDeriv_apply, Pi.add_apply] at hd; rw [hd, mul_add]
      have ha1 : shiftDeriv (diracConfig x) (shiftDeriv kl.1 g) =
          shiftDeriv (diracConfig x + kl.1) g := by
        ext k; simp only [shiftDeriv_apply]; rw [← add_assoc, add_comm kl.1 (diracConfig x)]
      have ha2 : shiftDeriv (diracConfig x) (shiftDeriv kl.2 h) =
          shiftDeriv (diracConfig x + kl.2) h := by
        ext k; simp only [shiftDeriv_apply]; rw [← add_assoc, add_comm kl.2 (diracConfig x)]
      rw [ha1, ha2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

private lemma shiftDeriv_dirac_poissonFinConv {L X R : Type*} [Fintype L] [CommSemiring R]
    (x : X) (gs : L → (X →₀ ℕ) → R) (n : X →₀ ℕ) :
    shiftDeriv (diracConfig x) (poissonFinConv gs) n =
      ∑ l₀ : L, poissonFinConv
        (@Function.update L _ (Classical.decEq L) gs l₀ (shiftDeriv (diracConfig x) (gs l₀)))
        n := by
  classical
  rw [shiftDeriv_apply, poissonFinConv_apply, sum_poissonFinAntidiag_diracConfig_add]
  refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  rw [poissonFinConv_apply]; refine Finset.sum_congr rfl fun ks' _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  by_cases hll : l = l₀ <;> simp [hll]

/-- Higher-order Leibniz rule for a shift derivation $D^{\mathbf m}$ of a finite $L$-fold Poisson
convolution $\Conv_{l \in L} g_l$. -/
theorem shiftDeriv_poissonFinConv {L X R : Type*} [Fintype L] [CommSemiring R] (m : X →₀ ℕ)
    (gs : L → (X →₀ ℕ) → R) (n : X →₀ ℕ) :
    shiftDeriv m (poissonFinConv gs) n =
      ∑ ks ∈ poissonFinAntidiag L m,
        (multiMultinomial m ks : R) * poissonFinConv (fun l ↦ shiftDeriv (ks l) (gs l)) n := by
  classical
  induction m using config_induction generalizing n with
  | h0 => simp [poissonFinAntidiag_zero]
  | hadd x m' ih =>
    rw [shiftDeriv_add, shiftDeriv_apply, ih (diracConfig x + n),
      sum_poissonFinAntidiag_diracConfig_add]
    have hstep : ∀ ks' ∈ poissonFinAntidiag L m',
        (multiMultinomial m' ks' : R) *
            poissonFinConv (fun l ↦ shiftDeriv (ks' l) (gs l)) (diracConfig x + n) =
          ∑ l₀ : L, (multiMultinomial m' ks' : R) *
            poissonFinConv (fun l ↦ shiftDeriv
              (Function.update ks' l₀ (diracConfig x + ks' l₀) l) (gs l)) n := by
      intro ks' _
      have hd := shiftDeriv_dirac_poissonFinConv x (fun l ↦ shiftDeriv (ks' l) (gs l)) n
      rw [shiftDeriv_apply] at hd; rw [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
      congr 2; funext l; ext k; by_cases hll : l = l₀
      · subst hll; simp only [Function.update_self, shiftDeriv_apply]
        rw [← add_assoc, add_comm (ks' l) (diracConfig x)]
      · simp [hll]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]

/-- Multivariate binomial formula $(z + w)^{\mathbf n} = (z^\bullet \ast w^\bullet)(\mathbf n)$
expressing monomials of a pointwise sum as a Poisson convolution of monomials. -/
theorem configPow_add_eq_poissonConv {X R : Type*} [CommSemiring R] (z w : X → R) (n : X →₀ ℕ) :
    configPow (fun x ↦ z x + w x) n = poissonConv (configPow z) (configPow w) n := by
  induction n using config_induction with
  | h0 => simp
  | hadd x m ih =>
    rw [configPow_add, configPow_diracConfig, ih, add_mul]
    have hd := congrFun (shiftDeriv_dirac_poissonConv x (configPow z) (configPow w)) m
    rw [shiftDeriv_apply, Pi.add_apply] at hd
    have hz : shiftDeriv (diracConfig x) (configPow z) = fun k ↦ z x * configPow z k := by
      ext k; rw [shiftDeriv_apply, configPow_add, configPow_diracConfig]
    have hw : shiftDeriv (diracConfig x) (configPow w) = fun k ↦ w x * configPow w k := by
      ext k; rw [shiftDeriv_apply, configPow_add, configPow_diracConfig]
    have hrw : poissonConv (configPow z) (fun k ↦ w x * configPow w k) m =
        w x * poissonConv (configPow z) (configPow w) m := by
      rw [poissonConv_comm, const_mul_poissonConv, poissonConv_comm]
    rw [hd, hz, hw, const_mul_poissonConv, hrw]

/-- Right convolution inverse $(1 \ast (-1)^{|\bullet|}) = 1_\ast$ of the constant unit function
with the alternating sign character. -/
theorem poissonConv_const_one_alternatingSign {X : Type*} :
    poissonConv (fun _ : X →₀ ℕ ↦ (1 : ℂ)) alternatingSign = convOne := by
  ext n
  have hone : (fun _ : X →₀ ℕ ↦ (1 : ℂ)) = configPow (fun _ : X ↦ (1 : ℂ)) := by
    ext k; rw [configPow_def, Finsupp.prod]; simp
  have halt : (alternatingSign : (X →₀ ℕ) → ℂ) = configPow (fun _ : X ↦ (-1 : ℂ)) := by
    ext k; induction k using config_induction with
    | h0 => simp
    | hadd x m ih =>
      rw [alternatingSign_apply, configCard_add, configCard_diracConfig, pow_add, pow_one,
        configPow_add, configPow_diracConfig, ← alternatingSign_apply, ih]
  rw [hone, halt, ← configPow_add_eq_poissonConv]; simp only [add_neg_cancel]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [convOne_of_ne_zero hn, configPow_def, Finsupp.prod]
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hn
    exact Finset.prod_eq_zero hx (zero_pow (Finsupp.mem_support_iff.mp hx))

/-- Left convolution inverse $((-1)^{|\bullet|} \ast 1) = 1_\ast$ of the constant unit function
with the alternating sign character. -/
theorem poissonConv_alternatingSign_const_one {X : Type*} :
    poissonConv alternatingSign (fun _ : X →₀ ℕ ↦ (1 : ℂ)) = convOne := by
  rw [poissonConv_comm, poissonConv_const_one_alternatingSign]

/-! ### 4. Multiplicative Poisson Evaluation Identities -/

private noncomputable def sigmaPoissonFinAntidiagEquiv (L X : Type*) [Fintype L] :
    (Σ n : X →₀ ℕ, {ks : L → (X →₀ ℕ) // ks ∈ poissonFinAntidiag L n}) ≃ (L → (X →₀ ℕ)) where
  toFun p := p.2.1
  invFun ks := ⟨∑ l : L, ks l, ⟨ks, mem_poissonFinAntidiag.mpr rfl⟩⟩
  left_inv := fun ⟨_, _, hks⟩ ↦ by cases mem_poissonFinAntidiag.mp hks; rfl
  right_inv _ := rfl

private noncomputable def sigmaPoissonAntidiagEquiv (X : Type*) :
    (Σ n : X →₀ ℕ, {kl : (X →₀ ℕ) × (X →₀ ℕ) // kl ∈ poissonAntidiag n}) ≃
      ((X →₀ ℕ) × (X →₀ ℕ)) where
  toFun p := p.2.1
  invFun kl := ⟨kl.1 + kl.2, ⟨kl, mem_poissonAntidiag.mpr rfl⟩⟩
  left_inv := fun ⟨_, _, hkl⟩ ↦ by cases mem_poissonAntidiag.mp hkl; rfl
  right_inv _ := rfl

private lemma configPow_finset_sum {ι X M : Type*} [CommMonoid M] (z : X → M) (s : Finset ι)
    (ks : ι → (X →₀ ℕ)) : configPow z (∑ i ∈ s, ks i) = ∏ i ∈ s, configPow z (ks i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, configPow_add, ih, Finset.prod_insert hi]

private lemma inv_configFactorial_mul_multiMultinomial_ennreal {L X : Type*} [Fintype L]
    {n : X →₀ ℕ} {ks : L → (X →₀ ℕ)} (h : ∑ l : L, ks l = n) :
    ((configFactorial n : ℝ≥0∞))⁻¹ * (multiMultinomial n ks : ℝ≥0∞) =
      ∏ l : L, ((configFactorial (ks l) : ℝ≥0∞))⁻¹ := by
  have hnat := multiMultinomial_mul_prod_factorial h
  have hm0 : (multiMultinomial n ks : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr fun hz ↦
    configFactorial_ne_zero n (by rw [← hnat, hz, zero_mul])
  have hm_top : (multiMultinomial n ks : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcast : (configFactorial n : ℝ≥0∞) =
      (multiMultinomial n ks : ℝ≥0∞) * ((∏ l : L, configFactorial (ks l) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat.symm
  have hprod_inv : (((∏ l : L, configFactorial (ks l) : ℕ) : ℝ≥0∞))⁻¹ =
      ∏ l : L, ((configFactorial (ks l) : ℝ≥0∞))⁻¹ := by
    rw [Nat.cast_prod]
    induction (Finset.univ : Finset L) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (configFactorial_ne_zero _)))
          (Or.inl (ENNReal.natCast_ne_top _)), ih]
  rw [hcast, ENNReal.mul_inv (Or.inl hm0) (Or.inl hm_top), mul_right_comm,
    ENNReal.inv_mul_cancel hm0 hm_top, one_mul, hprod_inv]

/-- Unconditional Poisson series evaluation identity in $\overline{\mathbb R}_+$ for the
generalized $L$-fold convolution operation. -/
theorem poissonEvalENNReal_genPoissonConv {L X : Type*} [Fintype L] (z : X → ℝ≥0∞)
    (g : (L → (X →₀ ℕ)) → ℝ≥0∞) :
    poissonEvalENNReal z (genPoissonConv g) =
      ∑' ks : L → (X →₀ ℕ),
        (∏ l : L, configPow z (ks l) / (configFactorial (ks l) : ℝ≥0∞)) * g ks := by
  let F : (L → (X →₀ ℕ)) → ℝ≥0∞ := fun ks ↦
    (∏ l : L, configPow z (ks l) / (configFactorial (ks l) : ℝ≥0∞)) * g ks
  rw [← (sigmaPoissonFinAntidiagEquiv L X).tsum_eq F, tsum_sigma', poissonEvalENNReal_def]
  refine tsum_congr fun n ↦ ?_
  simp only [sigmaPoissonFinAntidiagEquiv, Equiv.coe_fn_mk]
  rw [genPoissonConv_apply, Finset.mul_sum, tsum_fintype,
    Finset.sum_coe_sort (poissonFinAntidiag L n) F]
  refine Finset.sum_congr rfl fun ks hks ↦ ?_
  have hsum := mem_poissonFinAntidiag.mp hks
  simp only [F, div_eq_mul_inv, Finset.prod_mul_distrib]
  rw [← configPow_finset_sum, hsum, ← inv_configFactorial_mul_multiMultinomial_ennreal hsum]
  ring

private lemma tsum_prod_pi_ennreal {L α : Type*} [Fintype L] (F : L → α → ℝ≥0∞) :
    (∑' ks : L → α, ∏ l : L, F l (ks l)) = ∏ l : L, ∑' k : α, F l k := by
  have hfin : ∀ (m : ℕ) (G : Fin m → α → ℝ≥0∞),
      (∑' ks : Fin m → α, ∏ i : Fin m, G i (ks i)) = ∏ i : Fin m, ∑' k : α, G i k := by
    intro m; induction m with
    | zero => intro G; rw [tsum_fintype, Fintype.sum_unique]; simp
    | succ m ih =>
      intro G
      let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) := Fin.consEquiv (fun _ ↦ α)
      rw [← e.tsum_eq]
      have hprod : ∀ p : α × (Fin m → α),
          ∏ i : Fin (m + 1), G i (e p i) = G 0 p.1 * ∏ j : Fin m, G j.succ (p.2 j) :=
        fun p ↦ by rw [Fin.prod_univ_succ]; simp [e]
      simp_rw [hprod]
      rw [tsum_prod', Fin.prod_univ_succ, ← ih (fun j ↦ G j.succ)]
      simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]
  let eL := Fintype.equivFin L
  let ep : (Fin (Fintype.card L) → α) ≃ (L → α) := Equiv.piCongrLeft' (fun _ ↦ α) eL.symm
  rw [← ep.tsum_eq]
  have h1 : ∀ ks : Fin (Fintype.card L) → α,
      ∏ l : L, F l (ep ks l) = ∏ i : Fin (Fintype.card L), F (eL.symm i) (ks i) :=
    fun ks ↦ Fintype.prod_equiv eL _ _ fun l ↦ by simp [ep]
  simp_rw [h1]; rw [hfin]
  exact Fintype.prod_equiv eL.symm _ _ fun _ ↦ rfl

/-- Unconditional multiplicativity $\pi^z[\Conv_{l \in L} g_l] = \prod_{l \in L} \pi^z[g_l]$ of
Poisson series evaluation over $\overline{\mathbb R}_+$. -/
theorem poissonEvalENNReal_poissonFinConv {L X : Type*} [Fintype L] (z : X → ℝ≥0∞)
    (gs : L → (X →₀ ℕ) → ℝ≥0∞) :
    poissonEvalENNReal z (poissonFinConv gs) = ∏ l : L, poissonEvalENNReal z (gs l) := by
  have heq : poissonFinConv gs = genPoissonConv (fun ks ↦ ∏ l : L, gs l (ks l)) := by
    ext n; rw [poissonFinConv_apply, genPoissonConv_apply]
  rw [heq, poissonEvalENNReal_genPoissonConv]
  simp_rw [← Finset.prod_mul_distrib, poissonEvalENNReal_def]
  exact tsum_prod_pi_ennreal (fun l k ↦ configPow z k / (configFactorial k : ℝ≥0∞) * gs l k)

/-- Unconditional multiplicativity $\pi^z[g \ast h] = \pi^z[g] \cdot \pi^z[h]$ of binary Poisson
series evaluation over $\overline{\mathbb R}_+$. -/
theorem poissonEvalENNReal_poissonConv {X : Type*} (z : X → ℝ≥0∞) (g h : (X →₀ ℕ) → ℝ≥0∞) :
    poissonEvalENNReal z (poissonConv g h) =
      poissonEvalENNReal z g * poissonEvalENNReal z h := by
  rw [poissonConv_eq_poissonFinConv_bool, poissonEvalENNReal_poissonFinConv, Fintype.prod_bool,
    Bool.cond_true, Bool.cond_false]

private lemma enorm_configPow {X : Type*} (z : X → ℂ) (n : X →₀ ℕ) :
    ‖configPow z n‖ₑ = configPow (fun x ↦ ‖z x‖ₑ) n := by
  induction n using config_induction with
  | h0 => simp
  | hadd x m ih =>
    rw [configPow_add, configPow_diracConfig, eNorm_mul, ih, configPow_add, configPow_diracConfig]

private lemma enorm_poissonTerm {X : Type*} (z : X → ℂ) (n : X →₀ ℕ) (c : ℂ) :
    ‖configPow z n / (configFactorial n : ℂ) * c‖ₑ =
      configPow (fun x ↦ ‖z x‖ₑ) n / (configFactorial n : ℝ≥0∞) * ‖c‖ₑ := by
  have hnat : ‖(configFactorial n : ℂ)‖ₑ = (configFactorial n : ℝ≥0∞) := by simp [eNorm_eq_nnNorm]
  rw [eNorm_mul, div_eq_mul_inv, eNorm_mul,
    eNorm_inv (Nat.cast_ne_zero.mpr (configFactorial_ne_zero n)), hnat, enorm_configPow,
    ← div_eq_mul_inv]

private lemma shiftDeriv_enorm {X : Type*} (m : X →₀ ℕ) (g : (X →₀ ℕ) → ℂ) :
    shiftDeriv m (fun n ↦ ‖g n‖ₑ) = fun n ↦ ‖shiftDeriv m g n‖ₑ := by
  ext n; simp only [shiftDeriv_apply]

private lemma poissonEvalENNReal_mono {X : Type*} {z₁ z₂ : X → ℝ≥0∞} {g₁ g₂ : (X →₀ ℕ) → ℝ≥0∞}
    (hz : ∀ x, z₁ x ≤ z₂ x) (hg : ∀ n, g₁ n ≤ g₂ n) :
    poissonEvalENNReal z₁ g₁ ≤ poissonEvalENNReal z₂ g₂ := by
  rw [poissonEvalENNReal_def, poissonEvalENNReal_def]
  refine tsum_le_tsum fun n ↦ mul_le_mul' ?_ (hg n)
  rw [div_eq_mul_inv, div_eq_mul_inv]; refine mul_le_mul' ?_ le_rfl
  induction n using config_induction with
  | h0 => simp
  | hadd x m ih =>
    rw [configPow_add, configPow_diracConfig, configPow_add, configPow_diracConfig]
    exact mul_le_mul' (hz x) ih

/-- Absolute summability of the complex Poisson series whenever $\pi^{|z|}[|g|] < \infty$. -/
theorem summable_poissonEval {X : Type*} {z : X → ℂ} {g : (X →₀ ℕ) → ℂ}
    (h : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) :
    Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * g n) := by
  refine Summable.of_eNorm ?_
  have heq : (fun n : X →₀ ℕ ↦ ‖configPow z n / (configFactorial n : ℂ) * g n‖ₑ) =
      fun n ↦ configPow (fun x ↦ ‖z x‖ₑ) n / (configFactorial n : ℝ≥0∞) * ‖g n‖ₑ := by
    ext n; exact enorm_poissonTerm z n (g n)
  rw [heq, ← poissonEvalENNReal_def]; exact h.ne

/-- Extended-norm triangle inequality $|\pi^z[g]| \le \pi^{|z|}[|g|]$ for complex Poisson series
evaluation. -/
theorem norm_poissonEval_le {X : Type*} (z : X → ℂ) (g : (X →₀ ℕ) → ℂ) :
    ‖poissonEval z g‖ₑ ≤ poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) := by
  rw [poissonEval_def, poissonEvalENNReal_def]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have heq : (fun n : X →₀ ℕ ↦ ‖configPow z n / (configFactorial n : ℂ) * g n‖ₑ) =
      fun n ↦ configPow (fun x ↦ ‖z x‖ₑ) n / (configFactorial n : ℝ≥0∞) * ‖g n‖ₑ := by
    ext n; exact enorm_poissonTerm z n (g n)
  rw [heq]

/-- Summability of the complex Poisson series of a generalized $L$-fold convolution under
joint absolute summability. -/
theorem summable_poissonEval_genPoissonConv {L X : Type*} [Fintype L] {z : X → ℂ}
    {g : (L → (X →₀ ℕ)) → ℂ}
    (h : ∑' ks : L → (X →₀ ℕ),
      (∏ l : L, configPow (fun x ↦ ‖z x‖ₑ) (ks l) / (configFactorial (ks l) : ℝ≥0∞)) *
        ‖g ks‖ₑ < ⊤) :
    Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * genPoissonConv g n) := by
  refine summable_poissonEval (lt_of_le_of_lt ?_ h)
  rw [← poissonEvalENNReal_genPoissonConv]
  refine poissonEvalENNReal_mono (fun _ ↦ le_rfl) fun n ↦ ?_
  rw [genPoissonConv_apply, genPoissonConv_apply]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun ks _ ↦ ?_)
  have hnat : ‖(multiMultinomial n ks : ℂ)‖ₑ = (multiMultinomial n ks : ℝ≥0∞) := by
    simp [eNorm_eq_nnNorm]
  rw [eNorm_mul, hnat]

/-- Complex Poisson series evaluation identity for generalized $L$-fold convolutions under
joint absolute summability. -/
theorem poissonEval_genPoissonConv {L X : Type*} [Fintype L] {z : X → ℂ} {g : (L → (X →₀ ℕ)) → ℂ}
    (h : ∑' ks : L → (X →₀ ℕ),
      (∏ l : L, configPow (fun x ↦ ‖z x‖ₑ) (ks l) / (configFactorial (ks l) : ℝ≥0∞)) *
        ‖g ks‖ₑ < ⊤) :
    poissonEval z (genPoissonConv g) =
      ∑' ks : L → (X →₀ ℕ),
        (∏ l : L, configPow z (ks l) / (configFactorial (ks l) : ℂ)) * g ks := by
  let F : (L → (X →₀ ℕ)) → ℂ := fun ks ↦
    (∏ l : L, configPow z (ks l) / (configFactorial (ks l) : ℂ)) * g ks
  have hF_enorm : ∀ ks, ‖F ks‖ₑ =
      (∏ l : L, configPow (fun x ↦ ‖z x‖ₑ) (ks l) / (configFactorial (ks l) : ℝ≥0∞)) *
        ‖g ks‖ₑ := fun ks ↦ by
    simp only [F, eNorm_mul]; congr 1
    induction (Finset.univ : Finset L) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, eNorm_mul, ih]
      congr 1; simpa using enorm_poissonTerm z (ks a) 1
  have hF_sum : Summable F := Summable.of_eNorm (by simp_rw [hF_enorm]; exact h.ne)
  have he_sum : Summable (fun p ↦ F (sigmaPoissonFinAntidiagEquiv L X p)) :=
    (sigmaPoissonFinAntidiagEquiv L X).summable_iff.mpr hF_sum
  rw [← (sigmaPoissonFinAntidiagEquiv L X).tsum_eq F, he_sum.tsum_sigma, poissonEval_def]
  symm; refine tsum_congr fun n ↦ ?_
  simp only [sigmaPoissonFinAntidiagEquiv, Equiv.coe_fn_mk]
  rw [genPoissonConv_apply, Finset.mul_sum, tsum_fintype,
    Finset.sum_coe_sort (poissonFinAntidiag L n) F]
  refine Finset.sum_congr rfl fun ks hks ↦ ?_
  have hsum := mem_poissonFinAntidiag.mp hks
  have hcast : (configFactorial n : ℂ) =
      (multiMultinomial n ks : ℂ) * ∏ l : L, (configFactorial (ks l) : ℂ) := by
    exact_mod_cast (multiMultinomial_mul_prod_factorial hsum).symm
  have hp0 : (∏ l : L, (configFactorial (ks l) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (configFactorial_ne_zero (ks l))
  have hm0 : (multiMultinomial n ks : ℂ) ≠ 0 := fun hm ↦
    Nat.cast_ne_zero.mpr (configFactorial_ne_zero n) (by rw [hcast, hm, zero_mul])
  simp only [F, Finset.prod_div_distrib]; rw [← configPow_finset_sum, hsum, hcast]; field_simp

private lemma tsum_prod_pi_complex {L α : Type*} [Fintype L] (F : L → α → ℂ)
    (hF : ∀ l : L, ∑' k : α, ‖F l k‖ₑ < ⊤) :
    (∑' ks : L → α, ∏ l : L, F l (ks l)) = ∏ l : L, ∑' k : α, F l k := by
  have hfin : ∀ (m : ℕ) (G : Fin m → α → ℂ), (∀ i : Fin m, ∑' k : α, ‖G i k‖ₑ < ⊤) →
      (∑' ks : Fin m → α, ∏ i : Fin m, G i (ks i)) = ∏ i : Fin m, ∑' k : α, G i k := by
    intro m; induction m with
    | zero => intro G _; rw [tsum_fintype, Fintype.sum_unique]; simp
    | succ m ih =>
      intro G hG
      let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) := Fin.consEquiv (fun _ ↦ α)
      rw [← e.tsum_eq]
      have hprod : ∀ p : α × (Fin m → α),
          ∏ i : Fin (m + 1), G i (e p i) = G 0 p.1 * ∏ j : Fin m, G j.succ (p.2 j) :=
        fun p ↦ by rw [Fin.prod_univ_succ]; simp [e]
      simp_rw [hprod]
      let H : (Fin m → α) → ℂ := fun ks' ↦ ∏ j : Fin m, G j.succ (ks' j)
      have hG0_sum : Summable (G 0) := Summable.of_eNorm (hG 0).ne
      have hH_enorm_lt : ∑' ks' : Fin m → α, ‖H ks'‖ₑ < ⊤ := by
        have hen : ∀ ks', ‖H ks'‖ₑ = ∏ j : Fin m, ‖G j.succ (ks' j)‖ₑ := fun ks' ↦ by
          simp only [H]
          induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ihs => rw [Finset.prod_cons, Finset.prod_cons, eNorm_mul, ihs]
        simp_rw [hen]; rw [tsum_prod_pi_ennreal (fun (j : Fin m) (k : α) ↦ ‖G j.succ k‖ₑ)]
        exact ENNReal.prod_lt_top fun j _ ↦ hG j.succ
      have hH_sum : Summable H := Summable.of_eNorm hH_enorm_lt.ne
      have hprod_sum : Summable (fun p : α × (Fin m → α) ↦ G 0 p.1 * H p.2) := by
        refine Summable.of_eNorm ?_
        have hen2 : (∑' p : α × (Fin m → α), ‖G 0 p.1 * H p.2‖ₑ) =
            (∑' k : α, ‖G 0 k‖ₑ) * ∑' ks' : Fin m → α, ‖H ks'‖ₑ := by
          simp_rw [eNorm_mul]; rw [tsum_prod']
          simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]
        rw [hen2]; exact (ENNReal.mul_lt_top (hG 0) hH_enorm_lt).ne
      rw [← hG0_sum.tsum_mul_tsum hH_sum hprod_sum, Fin.prod_univ_succ,
        ih (fun j ↦ G j.succ) (fun j ↦ hG j.succ)]
  let eL := Fintype.equivFin L
  let ep : (Fin (Fintype.card L) → α) ≃ (L → α) := Equiv.piCongrLeft' (fun _ ↦ α) eL.symm
  rw [← ep.tsum_eq]
  have h1 : ∀ ks : Fin (Fintype.card L) → α,
      ∏ l : L, F l (ep ks l) = ∏ i : Fin (Fintype.card L), F (eL.symm i) (ks i) :=
    fun ks ↦ Fintype.prod_equiv eL _ _ fun l ↦ by simp [ep]
  simp_rw [h1]; rw [hfin _ (fun i ↦ F (eL.symm i)) (fun i ↦ hF (eL.symm i))]
  exact Fintype.prod_equiv eL.symm _ _ fun _ ↦ rfl

private lemma genPoissonConv_prod_lt_top {L X : Type*} [Fintype L] {z : X → ℂ}
    {gs : L → (X →₀ ℕ) → ℂ}
    (h : ∀ l : L, poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖gs l n‖ₑ) < ⊤) :
    ∑' ks : L → (X →₀ ℕ),
      (∏ l : L, configPow (fun x ↦ ‖z x‖ₑ) (ks l) / (configFactorial (ks l) : ℝ≥0∞)) *
        ‖∏ l : L, gs l (ks l)‖ₑ < ⊤ := by
  have hen : ∀ ks : L → (X →₀ ℕ), ‖∏ l : L, gs l (ks l)‖ₑ = ∏ l : L, ‖gs l (ks l)‖ₑ := fun ks ↦ by
    induction (Finset.univ : Finset L) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, eNorm_mul, ih]
  simp_rw [hen, ← Finset.prod_mul_distrib]
  rw [tsum_prod_pi_ennreal
    (fun l k ↦ configPow (fun x ↦ ‖z x‖ₑ) k / (configFactorial k : ℝ≥0∞) * ‖gs l k‖ₑ)]
  exact ENNReal.prod_lt_top fun l _ ↦ by rw [← poissonEvalENNReal_def]; exact h l

/-- Summability of the complex Poisson series of a finite $L$-fold convolution whenever each factor
has finite absolute Poisson series. -/
theorem summable_poissonEval_poissonFinConv {L X : Type*} [Fintype L] {z : X → ℂ}
    {gs : L → (X →₀ ℕ) → ℂ}
    (h : ∀ l : L, poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖gs l n‖ₑ) < ⊤) :
    Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * poissonFinConv gs n) := by
  have heq : poissonFinConv gs = genPoissonConv (fun ks ↦ ∏ l : L, gs l (ks l)) := by
    ext n; rw [poissonFinConv_apply, genPoissonConv_apply]
  rw [heq]; exact summable_poissonEval_genPoissonConv (genPoissonConv_prod_lt_top h)

/-- Multiplicativity $\pi^z[\Conv_{l \in L} g_l] = \prod_{l \in L} \pi^z[g_l]$ of complex Poisson
series evaluation whenever each factor is absolutely summable. -/
theorem poissonEval_poissonFinConv {L X : Type*} [Fintype L] {z : X → ℂ} {gs : L → (X →₀ ℕ) → ℂ}
    (h : ∀ l : L, poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖gs l n‖ₑ) < ⊤) :
    poissonEval z (poissonFinConv gs) = ∏ l : L, poissonEval z (gs l) := by
  have heq : poissonFinConv gs = genPoissonConv (fun ks ↦ ∏ l : L, gs l (ks l)) := by
    ext n; rw [poissonFinConv_apply, genPoissonConv_apply]
  rw [heq, poissonEval_genPoissonConv (genPoissonConv_prod_lt_top h)]
  simp_rw [← Finset.prod_mul_distrib, poissonEval_def]
  refine tsum_prod_pi_complex
    (fun l k ↦ configPow z k / (configFactorial k : ℂ) * gs l k) fun l ↦ ?_
  have hen : (fun k : X →₀ ℕ ↦ ‖configPow z k / (configFactorial k : ℂ) * gs l k‖ₑ) =
      fun k ↦ configPow (fun x ↦ ‖z x‖ₑ) k / (configFactorial k : ℝ≥0∞) * ‖gs l k‖ₑ := by
    ext k; exact enorm_poissonTerm z k (gs l k)
  rw [hen, ← poissonEvalENNReal_def]; exact h l

/-- Summability of the complex Poisson series of a binary convolution $g \ast h$ whenever $g$ and
$h$ have finite absolute Poisson series. -/
theorem summable_poissonEval_poissonConv {X : Type*} {z : X → ℂ} {g h : (X →₀ ℕ) → ℂ}
    (hg : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤)
    (hh : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖h n‖ₑ) < ⊤) :
    Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * poissonConv g h n) := by
  rw [poissonConv_eq_poissonFinConv_bool]
  exact summable_poissonEval_poissonFinConv fun | false => hh | true => hg

/-- Multiplicativity $\pi^z[g \ast h] = \pi^z[g] \cdot \pi^z[h]$ of binary complex Poisson series
evaluation under absolute summability. -/
theorem poissonEval_poissonConv {X : Type*} {z : X → ℂ} {g h : (X →₀ ℕ) → ℂ}
    (hg : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤)
    (hh : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖h n‖ₑ) < ⊤) :
    poissonEval z (poissonConv g h) = poissonEval z g * poissonEval z h := by
  rw [poissonConv_eq_poissonFinConv_bool,
    poissonEval_poissonFinConv (fun | false => hh | true => hg),
    Fintype.prod_bool, Bool.cond_true, Bool.cond_false]

/-! ### 5. Superposition Principle and Shifted Poisson Convolutions -/

/-- Shift derivations commute with the $\overline{\mathbb R}_+$-valued shifted Poisson operator
$\Pi^w$. -/
@[simp]
theorem shiftDeriv_poissonShiftENNReal {X : Type*} (m : X →₀ ℕ) (w : X → ℝ≥0∞)
    (g : (X →₀ ℕ) → ℝ≥0∞) :
    shiftDeriv m (poissonShiftENNReal w g) = poissonShiftENNReal w (shiftDeriv m g) := by
  ext k; simp only [shiftDeriv_apply, poissonShiftENNReal_apply]
  congr 1; ext l; simp only [shiftDeriv_apply, add_assoc]

/-- Shift derivations commute with the complex shifted Poisson operator $\Pi^w$. -/
@[simp]
theorem shiftDeriv_poissonShift {X : Type*} (m : X →₀ ℕ) (w : X → ℂ) (g : (X →₀ ℕ) → ℂ) :
    shiftDeriv m (poissonShift w g) = poissonShift w (shiftDeriv m g) := by
  ext k; simp only [shiftDeriv_apply, poissonShift_apply]
  congr 1; ext l; simp only [shiftDeriv_apply, add_assoc]

private lemma inv_configFactorial_mul_multiChoose_ennreal {X : Type*} {n k l : X →₀ ℕ}
    (h : k + l = n) :
    ((configFactorial n : ℝ≥0∞))⁻¹ * (multiChoose n k : ℝ≥0∞) =
      ((configFactorial k : ℝ≥0∞))⁻¹ * ((configFactorial l : ℝ≥0∞))⁻¹ := by
  let ks : Bool → (X →₀ ℕ) := fun b ↦ cond b k l
  have hsum : ∑ b : Bool, ks b = n := by rw [Fintype.sum_bool]; exact h
  have hm : multiMultinomial n ks = multiChoose n k := multiMultinomial_bool_eq_multiChoose hsum
  rw [← hm, inv_configFactorial_mul_multiMultinomial_ennreal hsum, Fintype.prod_bool]; rfl

/-- Unconditional superposition principle $\pi^{z + w}[g] = \pi^z[\Pi^w[g]]$ at the origin over
$\overline{\mathbb R}_+$. -/
theorem poissonEvalENNReal_add {X : Type*} (z w : X → ℝ≥0∞) (g : (X →₀ ℕ) → ℝ≥0∞) :
    poissonEvalENNReal (z + w) g = poissonEvalENNReal z (poissonShiftENNReal w g) := by
  let H : ((X →₀ ℕ) × (X →₀ ℕ)) → ℝ≥0∞ := fun kl ↦
    (configPow z kl.1 / (configFactorial kl.1 : ℝ≥0∞)) *
      ((configPow w kl.2 / (configFactorial kl.2 : ℝ≥0∞)) * g (kl.1 + kl.2))
  have hlhs : poissonEvalENNReal (z + w) g = ∑' kl : (X →₀ ℕ) × (X →₀ ℕ), H kl := by
    rw [← (sigmaPoissonAntidiagEquiv X).tsum_eq H, tsum_sigma', poissonEvalENNReal_def]
    refine tsum_congr fun n ↦ ?_
    simp only [sigmaPoissonAntidiagEquiv, Equiv.coe_fn_mk]
    rw [show configPow (z + w) n = poissonConv (configPow z) (configPow w) n from
        configPow_add_eq_poissonConv z w n,
      poissonConv_apply, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, tsum_fintype,
      Finset.sum_coe_sort (poissonAntidiag n) H]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum := mem_poissonAntidiag.mp hkl
    have hinv := inv_configFactorial_mul_multiChoose_ennreal hsum
    simp only [H, div_eq_mul_inv]; rw [hsum]
    calc (multiChoose n kl.1 : ℝ≥0∞) * configPow z kl.1 * configPow w kl.2 *
            ((configFactorial n : ℝ≥0∞))⁻¹ * g n
        = configPow z kl.1 * configPow w kl.2 *
            (((configFactorial n : ℝ≥0∞))⁻¹ * (multiChoose n kl.1 : ℝ≥0∞)) * g n := by ring
      _ = configPow z kl.1 * ((configFactorial kl.1 : ℝ≥0∞))⁻¹ *
            (configPow w kl.2 * ((configFactorial kl.2 : ℝ≥0∞))⁻¹ * g n) := by rw [hinv]; ring
  rw [hlhs, tsum_prod', poissonEvalENNReal_def]
  refine tsum_congr fun k ↦ ?_
  simp only [H, ENNReal.tsum_mul_left, poissonShiftENNReal_apply, poissonEvalENNReal_def,
    shiftDeriv_apply]

/-- Unconditional superposition principle $\Pi^{z + w}[g](\mathbf m) = \Pi^z[\Pi^w[g]](\mathbf m)$
for shifted Poisson operators over $\overline{\mathbb R}_+$. -/
theorem poissonShiftENNReal_add {X : Type*} (z w : X → ℝ≥0∞) (g : (X →₀ ℕ) → ℝ≥0∞)
    (m : X →₀ ℕ) :
    poissonShiftENNReal (z + w) g m = poissonShiftENNReal z (poissonShiftENNReal w g) m := by
  rw [poissonShiftENNReal_apply, poissonEvalENNReal_add, ← shiftDeriv_poissonShiftENNReal,
    poissonShiftENNReal_apply]

private lemma summable_superposition_pair {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ}
    (h : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) :
    Summable (fun kl : (X →₀ ℕ) × (X →₀ ℕ) ↦
      (configPow z kl.1 / (configFactorial kl.1 : ℂ)) *
        ((configPow w kl.2 / (configFactorial kl.2 : ℂ)) * g (kl.1 + kl.2))) := by
  refine Summable.of_eNorm ?_
  have hen : (∑' kl : (X →₀ ℕ) × (X →₀ ℕ),
      ‖(configPow z kl.1 / (configFactorial kl.1 : ℂ)) *
        ((configPow w kl.2 / (configFactorial kl.2 : ℂ)) * g (kl.1 + kl.2))‖ₑ) =
      poissonEvalENNReal (fun x ↦ ‖z x‖ₑ)
        (poissonShiftENNReal (fun x ↦ ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ)) := by
    rw [tsum_prod', poissonEvalENNReal_def]
    refine tsum_congr fun k ↦ ?_
    have h1 : ‖configPow z k / (configFactorial k : ℂ)‖ₑ =
        configPow (fun x ↦ ‖z x‖ₑ) k / (configFactorial k : ℝ≥0∞) := by
      simpa using enorm_poissonTerm z k 1
    have hterm : ∀ l : X →₀ ℕ,
        ‖(configPow z k / (configFactorial k : ℂ)) *
          ((configPow w l / (configFactorial l : ℂ)) * g (k + l))‖ₑ =
        (configPow (fun x ↦ ‖z x‖ₑ) k / (configFactorial k : ℝ≥0∞)) *
          (configPow (fun x ↦ ‖w x‖ₑ) l / (configFactorial l : ℝ≥0∞) * ‖g (k + l)‖ₑ) := fun l ↦ by
      rw [eNorm_mul, h1, enorm_poissonTerm w l (g (k + l))]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, poissonShiftENNReal_apply, shiftDeriv_enorm, poissonEvalENNReal_def]
    simp only [shiftDeriv_apply]
  rw [hen, ← poissonEvalENNReal_add]; exact h.ne

/-- Summability of the unshifted complex Poisson series for $z + w$ whenever
$\pi^{|z| + |w|}[|g|] < \infty$. -/
theorem summable_poissonEval_add_left {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ}
    (h : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) :
    Summable (fun n : X →₀ ℕ ↦ configPow (z + w) n / (configFactorial n : ℂ) * g n) :=
  summable_poissonEval (lt_of_le_of_lt
    (poissonEvalENNReal_mono (fun x ↦ eNorm_add_le (z x) (w x)) fun _ ↦ le_rfl) h)

/-- Summability of the outer complex Poisson series in $\pi^z[\Pi^w[g]]$ whenever
$\pi^{|z| + |w|}[|g|] < \infty$. -/
theorem summable_poissonEval_add_right {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ}
    (h : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) :
    Summable (fun k : X →₀ ℕ ↦ configPow z k / (configFactorial k : ℂ) * poissonShift w g k) :=
  (summable_superposition_pair h).prod.congr fun k ↦ by
    simp only [tsum_mul_left, poissonShift_apply, poissonEval_def, shiftDeriv_apply]

/-- Complex superposition principle $\pi^{z + w}[g] = \pi^z[\Pi^w[g]]$ at the origin under
dominant absolute summability $\pi^{|z| + |w|}[|g|] < \infty$. -/
theorem poissonEval_add {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ}
    (h : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) :
    poissonEval (z + w) g = poissonEval z (poissonShift w g) := by
  let H : ((X →₀ ℕ) × (X →₀ ℕ)) → ℂ := fun kl ↦
    (configPow z kl.1 / (configFactorial kl.1 : ℂ)) *
      ((configPow w kl.2 / (configFactorial kl.2 : ℂ)) * g (kl.1 + kl.2))
  have hH_sum : Summable H := summable_superposition_pair h
  have hlhs : poissonEval (z + w) g = ∑' kl : (X →₀ ℕ) × (X →₀ ℕ), H kl := by
    have he_sum : Summable (fun p ↦ H (sigmaPoissonAntidiagEquiv X p)) :=
      (sigmaPoissonAntidiagEquiv X).summable_iff.mpr hH_sum
    rw [← (sigmaPoissonAntidiagEquiv X).tsum_eq H, he_sum.tsum_sigma, poissonEval_def]
    refine tsum_congr fun n ↦ ?_
    simp only [sigmaPoissonAntidiagEquiv, Equiv.coe_fn_mk]
    rw [show configPow (z + w) n = poissonConv (configPow z) (configPow w) n from
        configPow_add_eq_poissonConv z w n,
      poissonConv_apply, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, tsum_fintype,
      Finset.sum_coe_sort (poissonAntidiag n) H]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum := mem_poissonAntidiag.mp hkl
    have hcast : (configFactorial n : ℂ) =
        (multiChoose n kl.1 : ℂ) * ((configFactorial kl.1 : ℂ) * (configFactorial kl.2 : ℂ)) := by
      exact_mod_cast (multiChoose_mul_factorial_of_add hsum).symm
    have hk0 : (configFactorial kl.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (configFactorial_ne_zero _)
    have hl0 : (configFactorial kl.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (configFactorial_ne_zero _)
    have hm0 : (multiChoose n kl.1 : ℂ) ≠ 0 := fun hm ↦
      Nat.cast_ne_zero.mpr (configFactorial_ne_zero n) (by rw [hcast, hm, zero_mul])
    simp only [H, ← div_eq_mul_inv]; rw [hsum, hcast]; field_simp
  rw [hlhs, hH_sum.tsum_prod, poissonEval_def]
  refine tsum_congr fun k ↦ ?_
  simp only [H, tsum_mul_left, poissonShift_apply, poissonEval_def, shiftDeriv_apply]

/-- Summability of the shifted complex Poisson series for $z + w$ at $\mathbf m$ whenever
$\Pi^{|z| + |w|}[|g|](\mathbf m) < \infty$. -/
theorem summable_poissonShift_add_left {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ} {m : X →₀ ℕ}
    (h : poissonShiftENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) m < ⊤) :
    Summable (fun n : X →₀ ℕ ↦ configPow (z + w) n / (configFactorial n : ℂ) * shiftDeriv m g n) :=
  by rw [poissonShiftENNReal_apply, shiftDeriv_enorm] at h; exact summable_poissonEval_add_left h

/-- Summability of the outer shifted complex Poisson series in $\Pi^z[\Pi^w[g]](\mathbf m)$
whenever $\Pi^{|z| + |w|}[|g|](\mathbf m) < \infty$. -/
theorem summable_poissonShift_add_right {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ} {m : X →₀ ℕ}
    (h : poissonShiftENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) m < ⊤) :
    Summable (fun k : X →₀ ℕ ↦
      configPow z k / (configFactorial k : ℂ) * shiftDeriv m (poissonShift w g) k) := by
  rw [shiftDeriv_poissonShift]; rw [poissonShiftENNReal_apply, shiftDeriv_enorm] at h
  exact summable_poissonEval_add_right h

/-- Summability of the inner complex Poisson series in $\Pi^w[g](\mathbf m + \mathbf k)$ at any
multi-index $\mathbf k$ with $z^{\mathbf k} \ne 0$ whenever
$\Pi^{|z| + |w|}[|g|](\mathbf m) < \infty$. -/
theorem summable_poissonShift_add_inner {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ} {m k : X →₀ ℕ}
    (h : poissonShiftENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) m < ⊤)
    (hzk : configPow z k ≠ 0) :
    Summable (fun l : X →₀ ℕ ↦
      configPow w l / (configFactorial l : ℂ) * shiftDeriv (m + k) g l) := by
  change poissonShiftENNReal ((fun x ↦ ‖z x‖ₑ) + (fun x ↦ ‖w x‖ₑ)) (fun n ↦ ‖g n‖ₑ) m < ⊤ at h
  rw [poissonShiftENNReal_add, poissonShiftENNReal_apply, poissonEvalENNReal_def] at h
  have hk_lt : configPow (fun x ↦ ‖z x‖ₑ) k / (configFactorial k : ℝ≥0∞) *
      poissonShiftENNReal (fun x ↦ ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) (m + k) < ⊤ := by
    have hle := le_tsum (fun k' ↦
      configPow (fun x ↦ ‖z x‖ₑ) k' / (configFactorial k' : ℝ≥0∞) *
        shiftDeriv m (poissonShiftENNReal (fun x ↦ ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ)) k') k
    rw [shiftDeriv_apply] at hle; exact lt_of_le_of_lt hle h
  have hfac_ne : configPow (fun x ↦ ‖z x‖ₑ) k / (configFactorial k : ℝ≥0∞) ≠ 0 := by
    have hc : ‖configPow z k / (configFactorial k : ℂ) * 1‖ₑ ≠ 0 := by
      rw [mul_one]
      exact eNorm_ne_zero.mpr (div_ne_zero hzk (Nat.cast_ne_zero.mpr (configFactorial_ne_zero k)))
    rwa [enorm_poissonTerm, eNorm_one, mul_one] at hc
  have hinner_lt : poissonShiftENNReal (fun x ↦ ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) (m + k) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hfac_ne] at hk_lt; exact lt_irrefl ⊤ hk_lt
  rw [poissonShiftENNReal_apply, shiftDeriv_enorm] at hinner_lt
  exact summable_poissonEval hinner_lt

/-- Complex superposition principle $\Pi^{z + w}[g](\mathbf m) = \Pi^z[\Pi^w[g]](\mathbf m)$ under
dominant absolute summability $\Pi^{|z| + |w|}[|g|](\mathbf m) < \infty$. -/
theorem poissonShift_add {X : Type*} {z w : X → ℂ} {g : (X →₀ ℕ) → ℂ} {m : X →₀ ℕ}
    (h : poissonShiftENNReal (fun x ↦ ‖z x‖ₑ + ‖w x‖ₑ) (fun n ↦ ‖g n‖ₑ) m < ⊤) :
    poissonShift (z + w) g m = poissonShift z (poissonShift w g) m := by
  rw [poissonShiftENNReal_apply, shiftDeriv_enorm] at h
  rw [poissonShift_apply, poissonEval_add h, ← shiftDeriv_poissonShift, poissonShift_apply]

/-- Homomorphism identity $\Pi^z[\Conv_{l \in L} g_l] = \Conv_{l \in L} \Pi^z[g_l]$ for the
$\overline{\mathbb R}_+$-valued shifted Poisson operator. -/
theorem poissonShiftENNReal_poissonFinConv {L X : Type*} [Fintype L] (z : X → ℝ≥0∞)
    (gs : L → (X →₀ ℕ) → ℝ≥0∞) (m : X →₀ ℕ) :
    poissonShiftENNReal z (poissonFinConv gs) m =
      poissonFinConv (fun l ↦ poissonShiftENNReal z (gs l)) m := by
  rw [poissonShiftENNReal_apply, poissonEvalENNReal_def]
  have hrew : ∀ n : X →₀ ℕ,
      configPow z n / (configFactorial n : ℝ≥0∞) * shiftDeriv m (poissonFinConv gs) n =
        ∑ ks ∈ poissonFinAntidiag L m, (multiMultinomial m ks : ℝ≥0∞) *
          (configPow z n / (configFactorial n : ℝ≥0∞) *
            poissonFinConv (fun l ↦ shiftDeriv (ks l) (gs l)) n) := fun n ↦ by
    rw [shiftDeriv_poissonFinConv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrew]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), poissonFinConv_apply]
  refine Finset.sum_congr rfl fun ks _ ↦ ?_
  rw [ENNReal.tsum_mul_left, ← poissonEvalENNReal_def, poissonEvalENNReal_poissonFinConv]
  simp only [poissonShiftENNReal_apply]

/-- Homomorphism identity $\Pi^z[g \ast h] = \Pi^z[g] \ast \Pi^z[h]$ for the
$\overline{\mathbb R}_+$-valued shifted Poisson operator. -/
theorem poissonShiftENNReal_poissonConv {X : Type*} (z : X → ℝ≥0∞) (g h : (X →₀ ℕ) → ℝ≥0∞)
    (m : X →₀ ℕ) :
    poissonShiftENNReal z (poissonConv g h) m =
      poissonConv (poissonShiftENNReal z g) (poissonShiftENNReal z h) m := by
  rw [poissonConv_eq_poissonFinConv_bool g h,
    poissonConv_eq_poissonFinConv_bool (poissonShiftENNReal z g) (poissonShiftENNReal z h),
    poissonShiftENNReal_poissonFinConv]
  congr 1; funext b; cases b <;> rfl

/-- Summability of the shifted complex Poisson series of a finite $L$-fold convolution under
shifted factorwise absolute summability. -/
theorem summable_poissonShift_poissonFinConv {L X : Type*} [Fintype L] {z : X → ℂ}
    {gs : L → (X →₀ ℕ) → ℂ} {m : X →₀ ℕ}
    (h : ∀ ks ∈ poissonFinAntidiag L m, ∀ l : L,
      poissonShiftENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖gs l n‖ₑ) (ks l) < ⊤) :
    Summable (fun n : X →₀ ℕ ↦
      configPow z n / (configFactorial n : ℂ) * shiftDeriv m (poissonFinConv gs) n) := by
  have hrew : (fun n : X →₀ ℕ ↦
      configPow z n / (configFactorial n : ℂ) * shiftDeriv m (poissonFinConv gs) n) =
      fun n ↦ ∑ ks ∈ poissonFinAntidiag L m, (multiMultinomial m ks : ℂ) *
        (configPow z n / (configFactorial n : ℂ) *
          poissonFinConv (fun l ↦ shiftDeriv (ks l) (gs l)) n) := by
    ext n; rw [shiftDeriv_poissonFinConv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  refine summable_sum fun ks hks ↦ (summable_poissonEval_poissonFinConv fun l ↦ ?_).mul_left _
  have hl := h ks hks l; rwa [poissonShiftENNReal_apply, shiftDeriv_enorm] at hl

/-- Homomorphism identity $\Pi^z[\Conv_{l \in L} g_l](\mathbf m) =
\big(\Conv_{l \in L} \Pi^z[g_l]\big)(\mathbf m)$ for complex shifted Poisson operators under
shifted factorwise absolute summability. -/
theorem poissonShift_poissonFinConv {L X : Type*} [Fintype L] {z : X → ℂ} {gs : L → (X →₀ ℕ) → ℂ}
    {m : X →₀ ℕ}
    (h : ∀ ks ∈ poissonFinAntidiag L m, ∀ l : L,
      poissonShiftENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖gs l n‖ₑ) (ks l) < ⊤) :
    poissonShift z (poissonFinConv gs) m = poissonFinConv (fun l ↦ poissonShift z (gs l)) m := by
  rw [poissonShift_apply, poissonEval_def]
  have hterm : ∀ n : X →₀ ℕ,
      configPow z n / (configFactorial n : ℂ) * shiftDeriv m (poissonFinConv gs) n =
        ∑ ks ∈ poissonFinAntidiag L m, (multiMultinomial m ks : ℂ) *
          (configPow z n / (configFactorial n : ℂ) *
            poissonFinConv (fun l ↦ shiftDeriv (ks l) (gs l)) n) := fun n ↦ by
    rw [shiftDeriv_poissonFinConv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  have hks_lt : ∀ ks ∈ poissonFinAntidiag L m, ∀ l : L,
      poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖shiftDeriv (ks l) (gs l) n‖ₑ) < ⊤ :=
    fun ks hks l ↦ by have hl := h ks hks l; rwa [poissonShiftENNReal_apply, shiftDeriv_enorm] at hl
  have hsum_ks : ∀ ks ∈ poissonFinAntidiag L m,
      Summable (fun n : X →₀ ℕ ↦ (multiMultinomial m ks : ℂ) *
        (configPow z n / (configFactorial n : ℂ) *
          poissonFinConv (fun l ↦ shiftDeriv (ks l) (gs l)) n)) :=
    fun ks hks ↦ (summable_poissonEval_poissonFinConv (hks_lt ks hks)).mul_left _
  rw [Summable.tsum_finsetSum hsum_ks, poissonFinConv_apply]
  refine Finset.sum_congr rfl fun ks hks ↦ ?_
  rw [tsum_mul_left, ← poissonEval_def, poissonEval_poissonFinConv (hks_lt ks hks)]
  simp only [poissonShift_apply]

/-- Homomorphism identity $\Pi^z[g \ast h](\mathbf m) = (\Pi^z[g] \ast \Pi^z[h])(\mathbf m)$ for
binary complex shifted Poisson operators under shifted factorwise absolute summability. -/
theorem poissonShift_poissonConv {X : Type*} {z : X → ℂ} {g h : (X →₀ ℕ) → ℂ} {m : X →₀ ℕ}
    (hgh : ∀ kl ∈ poissonAntidiag m,
      poissonShiftENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) kl.1 < ⊤ ∧
        poissonShiftENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖h n‖ₑ) kl.2 < ⊤) :
    poissonShift z (poissonConv g h) m = poissonConv (poissonShift z g) (poissonShift z h) m := by
  rw [poissonConv_eq_poissonFinConv_bool g h,
    poissonConv_eq_poissonFinConv_bool (poissonShift z g) (poissonShift z h)]
  have hcongr : (fun b : Bool ↦ cond b (poissonShift z g) (poissonShift z h)) =
      fun b : Bool ↦ poissonShift z (cond b g h) := by funext b; cases b <;> rfl
  rw [hcongr]
  refine poissonShift_poissonFinConv fun ks hks b ↦ ?_
  have hmem : (ks true, ks false) ∈ poissonAntidiag m := by
    have hs := mem_poissonFinAntidiag.mp hks; rw [Fintype.sum_bool] at hs
    exact mem_poissonAntidiag.mpr hs
  cases b
  · exact (hgh _ hmem).2
  · exact (hgh _ hmem).1

end Papers.arxiv_2606_29404
