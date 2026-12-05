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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_17313.JointCoercivity

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dimension-Free Joint Coercivity for Periodic Deblurring (`arXiv:2607.17313v1`, Appendix A.1)

Formalizes the periodic $n \times n$ toroidal grid $P_N = (\mathbb{Z}/n\mathbb{Z})^2$ ($N = n^2$),
the four-neighbor periodic grid Laplacian $L_N$, the 2D discrete Fourier transform and Plancherel
identity, periodic convolution $K_N u = h * u$ for a pixel-scale point-spread function
$h \in \ell^1(\mathbb{Z}^2)$, Proposition A.2 proving
dimension-free joint coercivity with $C_J > 0$ and $M_K > 0$ independent of $N$ and $z$, and
concrete non-degenerate inhabitation of `IsConsistent` and `JointCoercivity` on a $4 \times 4$
step-phantom deblurring problem.

## Main declarations

- **Periodic grid & Laplacian**:
  `Papers.arxiv_2607_17313.Grid2D`,
  `Papers.arxiv_2607_17313.periodicGridGraph`,
  `Papers.arxiv_2607_17313.periodicGridLaplacian`,
  `Papers.arxiv_2607_17313.normInner_periodicGridLaplacian_self`,
  `Papers.arxiv_2607_17313.normInner_periodicGridLaplacian_le_two_mul`.
- **2D Discrete Fourier Transform & symbols**:
  `Papers.arxiv_2607_17313.gridChar`,
  `Papers.arxiv_2607_17313.dft2D`,
  `Papers.arxiv_2607_17313.dft2D_inversion`,
  `Papers.arxiv_2607_17313.dft2D_parseval_inner`,
  `Papers.arxiv_2607_17313.dft2D_plancherel`,
  `Papers.arxiv_2607_17313.gridLaplacianSymbol`,
  `Papers.arxiv_2607_17313.dft2D_periodicGridLaplacian`,
  `Papers.arxiv_2607_17313.psfSymbol`,
  `Papers.arxiv_2607_17313.periodicConv`,
  `Papers.arxiv_2607_17313.dft2D_periodicConv`,
  `Papers.arxiv_2607_17313.normQ_two_periodicConv_le`,
  `Papers.arxiv_2607_17313.exists_pos_threshold_psfSymbol`.
- **Proposition A.2 & intended-domain witnesses**:
  `Papers.arxiv_2607_17313.jointCoercivity_periodicConv`,
  `Papers.arxiv_2607_17313.smoothingPSF5`,
  `Papers.arxiv_2607_17313.stepPhantom4`,
  `Papers.arxiv_2607_17313.intendedDomain_consistent_and_jointCoercive_periodic4`.

## Source correspondence

Corresponds to `iterated_graph_Laplacian.tex` Appendix A,
Subsection A.1: `\label{eq:graph-form-comparison}`,
Proposition A.2, and
`\label{eq:high-bound-blur}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2607_17313

/-! ### 1. Periodic Two-Dimensional Grid and Nearest-Neighbor Laplacian -/

section PeriodicGrid

/-- The two-dimensional periodic pixel grid $P_N = (\mathbb{Z}/n\mathbb{Z})^2$ of cardinality
$N = n^2$. -/
abbrev Grid2D (n : ℕ) := ZMod n × ZMod n

/-- Horizontal unit step $(1, 0)$ on $(\mathbb{Z}/n\mathbb{Z})^2$. -/
def gridStepE1 (n : ℕ) : Grid2D n := ((1 : ZMod n), (0 : ZMod n))

/-- Vertical unit step $(0, 1)$ on $(\mathbb{Z}/n\mathbb{Z})^2$. -/
def gridStepE2 (n : ℕ) : Grid2D n := ((0 : ZMod n), (1 : ZMod n))

/-- Periodic four-nearest-neighbor simple graph on $P_N = (\mathbb{Z}/n\mathbb{Z})^2$. -/
def periodicGridGraph (n : ℕ) : SimpleGraph (Grid2D n) where
  Adj i j := i ≠ j ∧
    (j - i = gridStepE1 n ∨ j - i = -gridStepE1 n ∨
     j - i = gridStepE2 n ∨ j - i = -gridStepE2 n)
  symm := ⟨fun i j h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have hneg : i - j = -(j - i) := (neg_sub j i).symm
    rw [hneg]
    rcases h.2 with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl (by rw [h1]))
    · exact Or.inl (by rw [h2, neg_neg])
    · exact Or.inr (Or.inr (Or.inr (by rw [h3])))
    · exact Or.inr (Or.inr (Or.inl (by rw [h4, neg_neg])))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Periodic four-nearest-neighbor grid Laplacian
$(L_N u)(i) = \sum_{j \sim i} (u(i) - u(j))$ on $P_N = (\mathbb{Z}/n\mathbb{Z})^2$. -/
def periodicGridLaplacian (n : ℕ) : (Grid2D n → ℝ) →ₗ[ℝ] (Grid2D n → ℝ) where
  toFun u i :=
    (u i - u (i + gridStepE1 n)) + (u i - u (i - gridStepE1 n)) +
    (u i - u (i + gridStepE2 n)) + (u i - u (i - gridStepE2 n))
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional evaluation of `periodicGridLaplacian`. -/
lemma periodicGridLaplacian_apply (n : ℕ) (u : Grid2D n → ℝ) (i : Grid2D n) :
    periodicGridLaplacian n u i =
      (u i - u (i + gridStepE1 n)) + (u i - u (i - gridStepE1 n)) +
      (u i - u (i + gridStepE2 n)) + (u i - u (i - gridStepE2 n)) := rfl

private lemma sum_step_diff_eq_sum_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (u : G → ℝ) (e : G) :
    ∑ i : G, ((u i - u (i + e)) + (u i - u (i - e))) * u i =
      ∑ i : G, (u i - u (i + e)) ^ 2 := by
  have hshift : ∑ i : G, (u i - u (i - e)) * u i =
      ∑ i : G, (u (i + e) - u i) * u (i + e) := by
    simpa [add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight e) (fun i : G ↦ (u i - u (i - e)) * u i)).symm
  calc ∑ i : G, ((u i - u (i + e)) + (u i - u (i - e))) * u i
      = (∑ i : G, (u i - u (i + e)) * u i) + ∑ i : G, (u i - u (i - e)) * u i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : G, (u i - u (i + e)) * u i) + ∑ i : G, (u (i + e) - u i) * u (i + e) := by
          rw [hshift]
    _ = ∑ i : G, (u i - u (i + e)) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Dirichlet-form identity for the periodic nearest-neighbor Laplacian:
$$\langle L_N u, u \rangle = \frac{1}{N} \sum_{i \in P_N}
  \bigl((u(i) - u(i + e_1))^2 + (u(i) - u(i + e_2))^2\bigr).$$ -/
theorem normInner_periodicGridLaplacian_self (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) :
    normInner (periodicGridLaplacian n u) u =
      (∑ i : Grid2D n, ((u i - u (i + gridStepE1 n)) ^ 2 + (u i - u (i + gridStepE2 n)) ^ 2)) /
        (Fintype.card (Grid2D n) : ℝ) := by
  rw [normInner_apply]
  congr 1
  have hsplit : ∑ i : Grid2D n, periodicGridLaplacian n u i * u i =
      (∑ i : Grid2D n, ((u i - u (i + gridStepE1 n)) + (u i - u (i - gridStepE1 n))) * u i) +
      (∑ i : Grid2D n, ((u i - u (i + gridStepE2 n)) + (u i - u (i - gridStepE2 n))) * u i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [periodicGridLaplacian_apply]
    ring
  rw [hsplit, sum_step_diff_eq_sum_sq u (gridStepE1 n), sum_step_diff_eq_sum_sq u (gridStepE2 n),
    ← Finset.sum_add_distrib]

/-- Dirichlet-form comparison between `periodicGridLaplacian n` and any graph $G$ containing the
nearest-neighbor grid edges:
$\langle L_N u, u \rangle \le 2 \langle L_G u, u \rangle$ for all $n \ge 1$. -/
theorem normInner_periodicGridLaplacian_le_two_mul (n : ℕ) [NeZero n]
    {G : SimpleGraph (Grid2D n)} [DecidableRel G.Adj]
    (hG : periodicGridGraph n ≤ G) (u : Grid2D n → ℝ) :
    normInner (periodicGridLaplacian n u) u ≤
      2 * normInner (graphLaplacian (unitGraphWeight G) u) u := by
  have hunw_symm : ∀ i j : Grid2D n, unitGraphWeight G i j = unitGraphWeight G j i :=
    fun i j ↦ by simp only [unitGraphWeight_def, G.adj_comm]
  rw [normInner_periodicGridLaplacian_self, normInner_graphLaplacian_self hunw_symm]
  have hcard_pos : (0 : ℝ) < Fintype.card (Grid2D n) := Nat.cast_pos.mpr Fintype.card_pos
  have hrhs : 2 * ((∑ i : Grid2D n, ∑ j : Grid2D n, unitGraphWeight G i j * (u i - u j) ^ 2) /
      (2 * (Fintype.card (Grid2D n) : ℝ))) =
      (∑ i : Grid2D n, ∑ j : Grid2D n, unitGraphWeight G i j * (u i - u j) ^ 2) /
        (Fintype.card (Grid2D n) : ℝ) := by
    field_simp [hcard_pos.ne']
  rw [hrhs]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hcard_pos.le
  by_cases hn1 : n = 1
  · subst hn1
    have hsub : Subsingleton (Grid2D 1) := inferInstance
    rw [hsub.elim (i + gridStepE1 1) i, hsub.elim (i + gridStepE2 1) i]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
    by_cases hadj : G.Adj i j <;> simp [unitGraphWeight_def, hadj]
  · have h10 : (1 : ZMod n) ≠ 0 := by
      intro h0
      have hlt : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne n, hn1⟩
      have hv : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt hlt
      rw [h0, ZMod.val_zero] at hv
      exact zero_ne_one hv
    have hne1 : i ≠ i + gridStepE1 n := by
      intro heq
      have h0 : gridStepE1 n = 0 := add_left_cancel (heq.symm.trans (add_zero i).symm)
      exact h10 (congr_arg Prod.fst h0)
    have hne2 : i ≠ i + gridStepE2 n := by
      intro heq
      have h0 : gridStepE2 n = 0 := add_left_cancel (heq.symm.trans (add_zero i).symm)
      exact h10 (congr_arg Prod.snd h0)
    have h12 : i + gridStepE1 n ≠ i + gridStepE2 n := by
      intro heq
      have hstep : gridStepE1 n = gridStepE2 n := add_left_cancel heq
      exact h10 (congr_arg Prod.fst hstep)
    have hadj1 : G.Adj i (i + gridStepE1 n) :=
      hG (show (periodicGridGraph n).Adj i (i + gridStepE1 n) from
        ⟨hne1, Or.inl (add_sub_cancel_left i _)⟩)
    have hadj2 : G.Adj i (i + gridStepE2 n) :=
      hG (show (periodicGridGraph n).Adj i (i + gridStepE2 n) from
        ⟨hne2, Or.inr (Or.inr (Or.inl (add_sub_cancel_left i _)))⟩)
    let s : Finset (Grid2D n) := {i + gridStepE1 n, i + gridStepE2 n}
    have hsub : s ⊆ Finset.univ := Finset.subset_univ s
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun j : Grid2D n ↦ unitGraphWeight G i j * (u i - u j) ^ 2)
      (fun j _ _ ↦ mul_nonneg
        (by by_cases h : G.Adj i j <;> simp [unitGraphWeight_def, h]) (sq_nonneg _))
    rw [Finset.sum_pair h12] at hsum_sub
    have hw1 : unitGraphWeight G i (i + gridStepE1 n) = 1 := by
      simp [unitGraphWeight_def, hadj1]
    have hw2 : unitGraphWeight G i (i + gridStepE2 n) = 1 := by
      simp [unitGraphWeight_def, hadj2]
    rw [hw1, hw2, one_mul, one_mul] at hsum_sub
    exact hsum_sub

end PeriodicGrid

/-! ### 2. Two-Dimensional Discrete Fourier Transform on `Grid2D n` -/

section DiscreteFourier2D

/-- Two-dimensional Fourier character
$\chi_n(k, x) = \exp\!\bigl(2\pi i (k_1 x_1 + k_2 x_2)/n\bigr)$ on
$P_N = (\mathbb{Z}/n\mathbb{Z})^2$. -/
noncomputable def gridChar (n : ℕ) [NeZero n] (k x : Grid2D n) : ℂ :=
  ((AddChar.zmod n k.1 x.1 : Circle) : ℂ) *
    ((AddChar.zmod n k.2 x.2 : Circle) : ℂ)

lemma gridChar_zero_right (n : ℕ) [NeZero n] (k : Grid2D n) :
    gridChar n k 0 = 1 := by
  simp [gridChar]

lemma gridChar_eq_exp (n : ℕ) [NeZero n] (k x : Grid2D n) :
    gridChar n k x =
      Complex.exp (2 * Real.pi * Complex.I *
        (((k.1.val : ℂ) * (x.1.val : ℂ) + (k.2.val : ℂ) * (x.2.val : ℂ)) / (n : ℂ))) := by
  have h1 : ((AddChar.zmod n k.1 x.1 : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((k.1.val : ℂ) * (x.1.val : ℂ) / (n : ℂ))) := by
    have hk : ((k.1.val : ℤ) : ZMod n) = k.1 := by simp
    have hx : ((x.1.val : ℤ) : ZMod n) = x.1 := by simp
    conv_lhs => rw [← hk, ← hx, AddChar.zmod_intCast, Circle.coe_exp]
    push_cast
    congr 1
    ring
  have h2 : ((AddChar.zmod n k.2 x.2 : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((k.2.val : ℂ) * (x.2.val : ℂ) / (n : ℂ))) := by
    have hk : ((k.2.val : ℤ) : ZMod n) = k.2 := by simp
    have hx : ((x.2.val : ℤ) : ZMod n) = x.2 := by simp
    conv_lhs => rw [← hk, ← hx, AddChar.zmod_intCast, Circle.coe_exp]
    push_cast
    congr 1
    ring
  rw [gridChar, h1, h2, ← Complex.exp_add]
  congr 1
  ring

lemma gridChar_comm (n : ℕ) [NeZero n] (k x : Grid2D n) :
    gridChar n k x = gridChar n x k := by
  rw [gridChar_eq_exp, gridChar_eq_exp]
  congr 1
  ring

lemma gridChar_add_right (n : ℕ) [NeZero n] (k x y : Grid2D n) :
    gridChar n k (x + y) = gridChar n k x * gridChar n k y := by
  simp only [gridChar, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

lemma gridChar_add_left (n : ℕ) [NeZero n] (k l x : Grid2D n) :
    gridChar n (k + l) x = gridChar n k x * gridChar n l x := by
  rw [gridChar_comm n (k + l) x, gridChar_add_right, gridChar_comm n x k, gridChar_comm n x l]

private lemma zmod_neg_left_apply (n : ℕ) [NeZero n] (a b : ZMod n) :
    AddChar.zmod n (-a) b = (AddChar.zmod n a b)⁻¹ := by
  have h0 : AddChar.zmod n (a + -a) b = 1 := by simp
  rw [AddChar.zmod_add, mul_apply] at h0
  exact eq_inv_of_mul_eq_one_right h0

lemma star_gridChar (n : ℕ) [NeZero n] (k x : Grid2D n) :
    star (gridChar n k x) = gridChar n (-k) x := by
  have h1 : star ((AddChar.zmod n k.1 x.1 : Circle) : ℂ) =
      ((AddChar.zmod n (-k.1) x.1 : Circle) : ℂ) := by
    rw [zmod_neg_left_apply, Circle.coe_inv_eq_conj, starRingEnd_apply]
  have h2 : star ((AddChar.zmod n k.2 x.2 : Circle) : ℂ) =
      ((AddChar.zmod n (-k.2) x.2 : Circle) : ℂ) := by
    rw [zmod_neg_left_apply, Circle.coe_inv_eq_conj, starRingEnd_apply]
  rw [gridChar, gridChar, star_mul', Prod.fst_neg, Prod.snd_neg, h1, h2]

lemma gridChar_sub_right (n : ℕ) [NeZero n] (k x y : Grid2D n) :
    gridChar n k (x - y) = gridChar n k x * gridChar n (-k) y := by
  rw [sub_eq_add_neg, gridChar_add_right]
  congr 1
  have h1 : AddChar.zmod n k.1 (-y.1) = AddChar.zmod n (-k.1) y.1 := by
    rw [AddChar.map_neg_eq_inv, zmod_neg_left_apply]
  have h2 : AddChar.zmod n k.2 (-y.2) = AddChar.zmod n (-k.2) y.2 := by
    rw [AddChar.map_neg_eq_inv, zmod_neg_left_apply]
  simp only [gridChar, Prod.fst_neg, Prod.snd_neg, h1, h2]

private lemma sum_zmodChar_mul_star (n : ℕ) [NeZero n] (a b : ZMod n) :
    ∑ x : ZMod n, ((AddChar.zmod n a x : Circle) : ℂ) *
        star ((AddChar.zmod n b x : Circle) : ℂ) =
      if a = b then (n : ℂ) else 0 := by
  let ψ : AddChar (ZMod n) ℂ := AddChar.circleEquivComplex (AddChar.zmod n (a - b))
  have hexp := AddChar.expect_eq_ite ψ
  rw [Fintype.expect_eq_sum_div_card] at hexp
  have hcard : (Fintype.card (ZMod n) : ℂ) = (n : ℂ) := by simp
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hcard] at hexp
  have hterm : ∀ x : ZMod n,
      ((AddChar.zmod n a x : Circle) : ℂ) * star ((AddChar.zmod n b x : Circle) : ℂ) = ψ x := by
    intro x
    have hsub : AddChar.zmod n (a - b) x = AddChar.zmod n a x * (AddChar.zmod n b x)⁻¹ := by
      rw [sub_eq_add_neg, AddChar.zmod_add, mul_apply, zmod_neg_left_apply]
    change ((AddChar.zmod n a x : Circle) : ℂ) * star ((AddChar.zmod n b x : Circle) : ℂ) =
      ((AddChar.zmod n (a - b) x : Circle) : ℂ)
    rw [hsub, Circle.coe_mul, Circle.coe_inv_eq_conj, starRingEnd_apply]
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    have hψ0 : ψ = 0 := by
      ext x
      change ((AddChar.zmod n (a - a) x : Circle) : ℂ) = 1
      simp
    simp only [hψ0, ↓reduceIte] at hexp
    simp only [↓reduceIte]
    have h2 := (div_eq_iff hn0).mp hexp
    rwa [one_mul, ← hψ0] at h2
  · have hψ0 : ψ ≠ 0 := by
      intro hzero
      apply hab
      have h1 : AddChar.zmod n (a - b) = AddChar.zmod n 0 := by
        ext x
        have hx := DFunLike.congr_fun hzero x
        change ((AddChar.zmod n (a - b) x : Circle) : ℂ) = 1 at hx
        simpa using hx
      exact sub_eq_zero.mp (AddChar.zmod_inj.mp h1)
    simp only [hψ0, ↓reduceIte] at hexp
    simp only [hab, ↓reduceIte]
    simpa [hn0] using hexp

/-- Exact character orthogonality on $P_N = (\mathbb{Z}/n\mathbb{Z})^2$:
$$\sum_{x \in P_N} \chi_n(k, x) \overline{\chi_n(l, x)} =
  \begin{cases} N & \text{if } k = l, \\ 0 & \text{if } k \ne l. \end{cases}$$ -/
theorem sum_gridChar_mul_star (n : ℕ) [NeZero n] (k l : Grid2D n) :
    ∑ x : Grid2D n, gridChar n k x * star (gridChar n l x) =
      if k = l then (Fintype.card (Grid2D n) : ℂ) else 0 := by
  have hprod : ∑ x : Grid2D n, gridChar n k x * star (gridChar n l x) =
      (∑ x₁ : ZMod n, ((AddChar.zmod n k.1 x₁ : Circle) : ℂ) *
        star ((AddChar.zmod n l.1 x₁ : Circle) : ℂ)) *
      (∑ x₂ : ZMod n, ((AddChar.zmod n k.2 x₂ : Circle) : ℂ) *
        star ((AddChar.zmod n l.2 x₂ : Circle) : ℂ)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp only [gridChar, star_mul']
    ring
  rw [hprod, sum_zmodChar_mul_star n k.1 l.1, sum_zmodChar_mul_star n k.2 l.2]
  have hcard : (Fintype.card (Grid2D n) : ℂ) = (n : ℂ) * (n : ℂ) := by
    simp [Fintype.card_prod]
  rw [hcard]
  by_cases hk : k = l
  · subst hk
    simp
  · have hne : k.1 ≠ l.1 ∨ k.2 ≠ l.2 := by
      by_contra h
      push Not at h
      exact hk (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · simp [hk, h1]
    · simp [hk, h2]

/-- Normalized two-dimensional discrete Fourier transform on $P_N = (\mathbb{Z}/n\mathbb{Z})^2$:
$$\widehat{u}(k) = \frac{1}{N} \sum_{x \in P_N} u(x)\,\chi_n(-k, x).$$ -/
noncomputable def dft2D (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) (k : Grid2D n) : ℂ :=
  ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
    ∑ x : Grid2D n, (u x : ℂ) * gridChar n (-k) x

/-- Hermitian symmetry $\widehat{u}(-k) = \overline{\widehat{u}(k)}$ of the 2D DFT of a real-valued
grid function $u \in \mathbb{R}^{P_N}$. -/
lemma dft2D_neg (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) (k : Grid2D n) :
    dft2D n u (-k) = star (dft2D n u k) := by
  simp only [dft2D, neg_neg, star_mul', star_inv₀, star_natCast, star_sum, star_gridChar,
    Complex.star_def, Complex.conj_ofReal]

/-- Exact 2D Fourier inversion formula on $P_N$:
$u(x) = \sum_{k \in P_N} \widehat{u}(k)\,\chi_n(k, x)$. -/
theorem dft2D_inversion (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) (x : Grid2D n) :
    (u x : ℂ) = ∑ k : Grid2D n, dft2D n u k * gridChar n k x := by
  have hcard0 : (Fintype.card (Grid2D n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc (u x : ℂ)
      = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
          ((u x : ℂ) * (Fintype.card (Grid2D n) : ℂ)) := by
          rw [mul_left_comm, inv_mul_cancel₀ hcard0, mul_one]
    _ = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
          ∑ y : Grid2D n, (u y : ℂ) *
            (if x = y then (Fintype.card (Grid2D n) : ℂ) else 0) := by
          congr 1
          simp
    _ = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
          ∑ y : Grid2D n, (u y : ℂ) *
            ∑ k : Grid2D n, gridChar n x k * star (gridChar n y k) := by
          simp_rw [sum_gridChar_mul_star]
    _ = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
          ∑ y : Grid2D n, (u y : ℂ) *
            ∑ k : Grid2D n, gridChar n (-k) y * gridChar n k x := by
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← star_gridChar, gridChar_comm n k y, gridChar_comm n k x, mul_comm]
    _ = ∑ k : Grid2D n, dft2D n u k * gridChar n k x := by
          simp only [dft2D]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Parseval identity for the normalized inner product on $P_N$:
$\langle u, v \rangle =
  \mathrm{Re}\sum_{k \in P_N} \widehat{u}(k)\overline{\widehat{v}(k)}$. -/
theorem dft2D_parseval_inner (n : ℕ) [NeZero n] (u v : Grid2D n → ℝ) :
    normInner u v = (∑ k : Grid2D n, dft2D n u k * star (dft2D n v k)).re := by
  have hcard0 : (Fintype.card (Grid2D n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_c : (∑ k : Grid2D n, dft2D n u k * star (dft2D n v k)) =
      ((Fintype.card (Grid2D n) : ℂ))⁻¹ * ∑ x : Grid2D n, (u x : ℂ) * (v x : ℂ) := by
    calc ∑ k : Grid2D n, dft2D n u k * star (dft2D n v k)
        = ((Fintype.card (Grid2D n) : ℂ))⁻¹ * (((Fintype.card (Grid2D n) : ℂ))⁻¹ *
            ∑ y : Grid2D n, ∑ x : Grid2D n, (u x : ℂ) * (v y : ℂ) *
              ∑ k : Grid2D n, gridChar n (-x) k * star (gridChar n (-y) k)) := by
            simp only [dft2D, star_mul', star_inv₀, star_natCast, star_sum, Complex.star_def,
              Complex.conj_ofReal]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hx : gridChar n (-k) x = gridChar n (-x) k := by
              rw [← star_gridChar, gridChar_comm, star_gridChar]
            have hy : gridChar n (-k) y = gridChar n (-y) k := by
              rw [← star_gridChar, gridChar_comm, star_gridChar]
            rw [← Complex.star_def, hx, hy]
            ring
      _ = ((Fintype.card (Grid2D n) : ℂ))⁻¹ * ∑ x : Grid2D n, (u x : ℂ) * (v x : ℂ) := by
            simp_rw [sum_gridChar_mul_star, neg_inj]
            have hcollapse : ∑ y : Grid2D n, ∑ x : Grid2D n, (u x : ℂ) * (v y : ℂ) *
                (if x = y then (Fintype.card (Grid2D n) : ℂ) else 0) =
                (Fintype.card (Grid2D n) : ℂ) * ∑ x : Grid2D n, (u x : ℂ) * (v x : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp [mul_comm]
            rw [hcollapse]
            congr 1
            rw [← mul_assoc, inv_mul_cancel₀ hcard0, one_mul]
  rw [hsum_c, normInner_apply, div_eq_inv_mul]
  have hreal : (((Fintype.card (Grid2D n) : ℂ))⁻¹ *
      ∑ x : Grid2D n, (u x : ℂ) * (v x : ℂ)) =
      (((Fintype.card (Grid2D n) : ℝ)⁻¹ * ∑ x : Grid2D n, u x * v x : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re]

/-- Plancherel identity on $P_N$:
$\sum_{k \in P_N} |\widehat{u}(k)|^2 = \|u\|_2^2$. -/
theorem dft2D_plancherel (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) :
    ∑ k : Grid2D n, Complex.normSq (dft2D n u k) = normQ 2 u ^ 2 := by
  have hp := dft2D_parseval_inner n u u
  rw [normInner_self_eq_normQ_two_sq] at hp
  rw [hp]
  have hsum : (∑ k : Grid2D n, dft2D n u k * star (dft2D n u k)) =
      ((∑ k : Grid2D n, Complex.normSq (dft2D n u k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.ofReal_re]

end DiscreteFourier2D

/-! ### 3. Fourier Symbols of $L_N$ and $K_N = h * \cdot$, and Frequency Splitting -/

section FourierMultipliers

/-- Grid frequency angle $\theta(k) = (2\pi k_1 / n, 2\pi k_2 / n) \in [0, 2\pi)^2$ associated
with discrete wavevector $k = (k_1, k_2) \in (\mathbb{Z}/n\mathbb{Z})^2$. -/
noncomputable def gridAngle (n : ℕ) (k : Grid2D n) : ℝ × ℝ :=
  (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ), 2 * Real.pi * (k.2.val : ℝ) / (n : ℝ))

/-- Fourier symbol $\lambda(\theta) = 4 - 2\cos\theta_1 - 2\cos\theta_2$ of the periodic
nearest-neighbor grid Laplacian $L_N$. -/
noncomputable def gridLaplacianSymbol (θ : ℝ × ℝ) : ℝ :=
  4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2

lemma gridLaplacianSymbol_nonneg (θ : ℝ × ℝ) : 0 ≤ gridLaplacianSymbol θ := by
  have h1 : Real.cos θ.1 ≤ 1 := Real.cos_le_one θ.1
  have h2 : Real.cos θ.2 ≤ 1 := Real.cos_le_one θ.2
  dsimp only [gridLaplacianSymbol]
  linarith

private lemma cos_gridAngle_neg_zmod (n : ℕ) [NeZero n] (a : ZMod n) :
    Real.cos (2 * Real.pi * ((-a).val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (a.val : ℝ) / (n : ℝ)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have : NeZero a := ⟨ha⟩
    have hval : ((-a).val : ℝ) = (n : ℝ) - (a.val : ℝ) := by
      rw [ZMod.val_neg_of_ne_zero a, Nat.cast_sub (ZMod.val_lt a).le]
    rw [hval]
    have hangle : 2 * Real.pi * ((n : ℝ) - (a.val : ℝ)) / (n : ℝ) =
        2 * Real.pi - 2 * Real.pi * (a.val : ℝ) / (n : ℝ) := by
      field_simp [hn0]
    rw [hangle, Real.cos_two_pi_sub]

/-- Symmetry $\lambda(\theta(-k)) = \lambda(\theta(k))$ under frequency negation. -/
lemma gridLaplacianSymbol_gridAngle_neg (n : ℕ) [NeZero n] (k : Grid2D n) :
    gridLaplacianSymbol (gridAngle n (-k)) = gridLaplacianSymbol (gridAngle n k) := by
  simp only [gridLaplacianSymbol, gridAngle, Prod.fst_neg, Prod.snd_neg,
    cos_gridAngle_neg_zmod]

private lemma gridChar_gridStepE1 (n : ℕ) [NeZero n] (k : Grid2D n) :
    gridChar n k (gridStepE1 n) = Complex.exp (Complex.I * ((gridAngle n k).1 : ℂ)) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [gridChar_eq_exp]
    simp [gridAngle]
  · have hn2 : 2 ≤ n := by
      have : n ≠ 0 := NeZero.ne n
      omega
    have : Fact (1 < n) := ⟨by omega⟩
    rw [gridChar_eq_exp]
    simp only [gridStepE1, ZMod.val_one, Nat.cast_one, mul_one, ZMod.val_zero, Nat.cast_zero,
      mul_zero, add_zero, gridAngle]
    push_cast
    congr 1
    ring

private lemma gridChar_gridStepE2 (n : ℕ) [NeZero n] (k : Grid2D n) :
    gridChar n k (gridStepE2 n) = Complex.exp (Complex.I * ((gridAngle n k).2 : ℂ)) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [gridChar_eq_exp]
    simp [gridAngle]
  · have hn2 : 2 ≤ n := by
      have : n ≠ 0 := NeZero.ne n
      omega
    have : Fact (1 < n) := ⟨by omega⟩
    rw [gridChar_eq_exp]
    simp only [gridStepE2, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add, ZMod.val_one,
      Nat.cast_one, mul_one, gridAngle]
    push_cast
    congr 1
    ring

private lemma dft2D_shift (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) (e k : Grid2D n) :
    dft2D n (fun i ↦ u (i + e)) k = gridChar n k e * dft2D n u k := by
  simp only [dft2D]
  rw [mul_left_comm]
  congr 1
  have hshift : ∑ x : Grid2D n, (u (x + e) : ℂ) * gridChar n (-k) x =
      ∑ x : Grid2D n, (u x : ℂ) * gridChar n (-k) (x - e) := by
    simpa [add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight e)
        (fun x : Grid2D n ↦ (u x : ℂ) * gridChar n (-k) (x - e))
  rw [hshift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gridChar_sub_right, neg_neg]
  ring

/-- Diagonalization of $L_N$ by the 2D discrete Fourier transform:
$\widehat{L_N u}(k) = \lambda(\theta(k))\,\widehat{u}(k)$. -/
theorem dft2D_periodicGridLaplacian (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) (k : Grid2D n) :
    dft2D n (periodicGridLaplacian n u) k =
      (gridLaplacianSymbol (gridAngle n k) : ℂ) * dft2D n u k := by
  have hdecomp : periodicGridLaplacian n u =
      (u - fun i ↦ u (i + gridStepE1 n)) + (u - fun i ↦ u (i - gridStepE1 n)) +
      (u - fun i ↦ u (i + gridStepE2 n)) + (u - fun i ↦ u (i - gridStepE2 n)) := by
    ext i
    simp [periodicGridLaplacian_apply]
  have hdft_sub : ∀ v w : Grid2D n → ℝ, dft2D n (v - w) k = dft2D n v k - dft2D n w k := by
    intro v w
    simp only [dft2D, Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have hdft_add : ∀ v w : Grid2D n → ℝ, dft2D n (v + w) k = dft2D n v k + dft2D n w k := by
    intro v w
    simp only [dft2D, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add]
  have hneg1 : (fun i : Grid2D n ↦ u (i - gridStepE1 n)) =
      fun i ↦ u (i + (-gridStepE1 n)) := by
    ext i; rw [sub_eq_add_neg]
  have hneg2 : (fun i : Grid2D n ↦ u (i - gridStepE2 n)) =
      fun i ↦ u (i + (-gridStepE2 n)) := by
    ext i; rw [sub_eq_add_neg]
  have hchar_neg1 : gridChar n k (-gridStepE1 n) =
      Complex.exp (-Complex.I * ((gridAngle n k).1 : ℂ)) := by
    have : gridChar n k (-gridStepE1 n) = gridChar n (-k) (gridStepE1 n) := by
      have h0 := gridChar_sub_right n k 0 (gridStepE1 n)
      simpa [gridChar_zero_right] using h0
    rw [this, ← star_gridChar, gridChar_gridStepE1, Complex.star_def, ← Complex.exp_conj]
    simp
  have hchar_neg2 : gridChar n k (-gridStepE2 n) =
      Complex.exp (-Complex.I * ((gridAngle n k).2 : ℂ)) := by
    have : gridChar n k (-gridStepE2 n) = gridChar n (-k) (gridStepE2 n) := by
      have h0 := gridChar_sub_right n k 0 (gridStepE2 n)
      simpa [gridChar_zero_right] using h0
    rw [this, ← star_gridChar, gridChar_gridStepE2, Complex.star_def, ← Complex.exp_conj]
    simp
  rw [hdecomp, hdft_add, hdft_add, hdft_add, hdft_sub, hdft_sub, hdft_sub, hdft_sub,
    hneg1, hneg2, dft2D_shift, dft2D_shift, dft2D_shift, dft2D_shift,
    gridChar_gridStepE1, gridChar_gridStepE2, hchar_neg1, hchar_neg2]
  have hcos1 : Complex.exp (Complex.I * ((gridAngle n k).1 : ℂ)) +
      Complex.exp (-Complex.I * ((gridAngle n k).1 : ℂ)) =
      2 * (Real.cos (gridAngle n k).1 : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((gridAngle n k).1 : ℂ) * Complex.I = Complex.I * ((gridAngle n k).1 : ℂ) :=
      mul_comm _ _
    have h2 : -((gridAngle n k).1 : ℂ) * Complex.I = -Complex.I * ((gridAngle n k).1 : ℂ) := by
      ring
    rw [h1, h2]
    ring
  have hcos2 : Complex.exp (Complex.I * ((gridAngle n k).2 : ℂ)) +
      Complex.exp (-Complex.I * ((gridAngle n k).2 : ℂ)) =
      2 * (Real.cos (gridAngle n k).2 : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((gridAngle n k).2 : ℂ) * Complex.I = Complex.I * ((gridAngle n k).2 : ℂ) :=
      mul_comm _ _
    have h2 : -((gridAngle n k).2 : ℂ) * Complex.I = -Complex.I * ((gridAngle n k).2 : ℂ) := by
      ring
    rw [h1, h2]
    ring
  simp only [gridLaplacianSymbol, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc (dft2D n u k - Complex.exp (Complex.I * ↑(gridAngle n k).1) * dft2D n u k) +
        (dft2D n u k - Complex.exp (-Complex.I * ↑(gridAngle n k).1) * dft2D n u k) +
        (dft2D n u k - Complex.exp (Complex.I * ↑(gridAngle n k).2) * dft2D n u k) +
        (dft2D n u k - Complex.exp (-Complex.I * ↑(gridAngle n k).2) * dft2D n u k)
      = (4 - (Complex.exp (Complex.I * ↑(gridAngle n k).1) +
            Complex.exp (-Complex.I * ↑(gridAngle n k).1)) -
          (Complex.exp (Complex.I * ↑(gridAngle n k).2) +
            Complex.exp (-Complex.I * ↑(gridAngle n k).2))) * dft2D n u k := by ring
    _ = (4 - 2 * ↑(Real.cos (gridAngle n k).1) - 2 * ↑(Real.cos (gridAngle n k).2)) *
          dft2D n u k := by rw [hcos1, hcos2]

/-- Spectral expression for the periodic grid Dirichlet form:
$\langle L_N u, u \rangle = \sum_{k \in P_N} \lambda(\theta(k))\,|\widehat{u}(k)|^2$. -/
theorem normInner_periodicGridLaplacian_eq_dft2D (n : ℕ) [NeZero n] (u : Grid2D n → ℝ) :
    normInner (periodicGridLaplacian n u) u =
      ∑ k : Grid2D n, gridLaplacianSymbol (gridAngle n k) * Complex.normSq (dft2D n u k) := by
  rw [dft2D_parseval_inner]
  simp_rw [dft2D_periodicGridLaplacian]
  have hsum : (∑ k : Grid2D n, (gridLaplacianSymbol (gridAngle n k) : ℂ) *
      dft2D n u k * star (dft2D n u k)) =
      ((∑ k : Grid2D n, gridLaplacianSymbol (gridAngle n k) *
        Complex.normSq (dft2D n u k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hsum, Complex.ofReal_re]

/-- Continuous Fourier symbol
$\widehat{h}(\theta) = \sum_{r \in \mathbb{Z}^2} h(r)\,e^{-i r \cdot \theta}$
of a pixel-scale point-spread function $h \in \ell^1(\mathbb{Z}^2)$. -/
noncomputable def psfSymbol (h : ℤ × ℤ → ℝ) (θ : ℝ × ℝ) : ℂ :=
  ∑' r : ℤ × ℤ, (h r : ℂ) *
    Complex.exp (-Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) + (r.2 : ℂ) * (θ.2 : ℂ)))

private lemma summable_periodicConv_term (n : ℕ) [NeZero n] {h : ℤ × ℤ → ℝ} (hh : Summable h)
    (u : Grid2D n → ℝ) (x : Grid2D n) :
    Summable (fun r : ℤ × ℤ ↦ h r * u (x - ((r.1 : ZMod n), (r.2 : ZMod n)))) :=
  Summable.of_norm_bounded (g := fun r ↦ |h r| * ‖u‖) (hh.abs.mul_right _)
    (fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u _) (abs_nonneg _))

/-- Periodic two-dimensional discrete convolution $(K_N u)(x) = (h * u)(x)$ on
$P_N = (\mathbb{Z}/n\mathbb{Z})^2$ generated by $h \in \ell^1(\mathbb{Z}^2)$. -/
noncomputable def periodicConv (n : ℕ) [NeZero n] (h : ℤ × ℤ → ℝ) (hh : Summable h) :
    (Grid2D n → ℝ) →ₗ[ℝ] (Grid2D n → ℝ) where
  toFun u x := ∑' r : ℤ × ℤ, h r * u (x - ((r.1 : ZMod n), (r.2 : ZMod n)))
  map_add' u v := by
    ext x
    simp only [Pi.add_apply]
    have hterm : (fun r : ℤ × ℤ ↦ h r * (u (x - ((r.1 : ZMod n), (r.2 : ZMod n))) +
        v (x - ((r.1 : ZMod n), (r.2 : ZMod n))))) =
        (fun r : ℤ × ℤ ↦ h r * u (x - ((r.1 : ZMod n), (r.2 : ZMod n))) +
          h r * v (x - ((r.1 : ZMod n), (r.2 : ZMod n)))) := by
      ext r; ring
    rw [hterm, (summable_periodicConv_term n hh u x).tsum_add
      (summable_periodicConv_term n hh v x)]
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hterm : (fun r : ℤ × ℤ ↦ h r * (c * u (x - ((r.1 : ZMod n), (r.2 : ZMod n))))) =
        (fun r : ℤ × ℤ ↦ c * (h r * u (x - ((r.1 : ZMod n), (r.2 : ZMod n))))) := by
      ext r; ring
    rw [hterm, tsum_mul_left]

private lemma gridChar_neg_intCast (n : ℕ) [NeZero n] (k : Grid2D n) (r : ℤ × ℤ) :
    gridChar n (-k) ((r.1 : ZMod n), (r.2 : ZMod n)) =
      Complex.exp (-Complex.I *
        ((r.1 : ℂ) * ((gridAngle n k).1 : ℂ) + (r.2 : ℂ) * ((gridAngle n k).2 : ℂ))) := by
  have h1 : ((AddChar.zmod n (-k.1) (r.1 : ZMod n) : Circle) : ℂ) =
      Complex.exp (-Complex.I * ((r.1 : ℂ) * ((gridAngle n k).1 : ℂ))) := by
    have hk : ((-k.1.val : ℤ) : ZMod n) = -k.1 := by
      simp [Int.cast_neg]
    conv_lhs => rw [← hk, AddChar.zmod_intCast, Circle.coe_exp]
    simp only [gridAngle]
    push_cast
    congr 1
    ring
  have h2 : ((AddChar.zmod n (-k.2) (r.2 : ZMod n) : Circle) : ℂ) =
      Complex.exp (-Complex.I * ((r.2 : ℂ) * ((gridAngle n k).2 : ℂ))) := by
    have hk : ((-k.2.val : ℤ) : ZMod n) = -k.2 := by
      simp [Int.cast_neg]
    conv_lhs => rw [← hk, AddChar.zmod_intCast, Circle.coe_exp]
    simp only [gridAngle]
    push_cast
    congr 1
    ring
  rw [gridChar, Prod.fst_neg, Prod.snd_neg, h1, h2, ← Complex.exp_add]
  congr 1
  ring

/-- Diagonalization of periodic convolution $K_N u = h * u$ by the 2D DFT:
$\widehat{K_N u}(k) = \widehat{h}(\theta(k))\,\widehat{u}(k)$. -/
theorem dft2D_periodicConv (n : ℕ) [NeZero n] {h : ℤ × ℤ → ℝ} (hh : Summable h)
    (u : Grid2D n → ℝ) (k : Grid2D n) :
    dft2D n (periodicConv n h hh u) k =
      psfSymbol h (gridAngle n k) * dft2D n u k := by
  have hs_x : ∀ x : Grid2D n, Summable (fun r : ℤ × ℤ ↦
      ((h r * u (x - ((r.1 : ZMod n), (r.2 : ZMod n))) : ℝ) : ℂ) * gridChar n (-k) x) := by
    intro x
    exact (Complex.summable_ofReal.mpr (summable_periodicConv_term n hh u x)).mul_right _
  simp only [dft2D, periodicConv, LinearMap.coe_mk, AddHom.coe_mk, psfSymbol]
  have hofReal : ∀ x : Grid2D n,
      (((∑' r : ℤ × ℤ, h r * u (x - ((r.1 : ZMod n), (r.2 : ZMod n)))) : ℝ) : ℂ) =
      ∑' r : ℤ × ℤ, ((h r * u (x - ((r.1 : ZMod n), (r.2 : ZMod n))) : ℝ) : ℂ) := by
    intro x
    exact Complex.ofReal_tsum _
  simp_rw [hofReal, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun x _ ↦ hs_x x), ← tsum_mul_left]
  congr 1
  ext r
  let rZ : Grid2D n := ((r.1 : ZMod n), (r.2 : ZMod n))
  have hshift : ∑ x : Grid2D n, (u (x - rZ) : ℂ) * gridChar n (-k) x =
      ∑ y : Grid2D n, (u y : ℂ) * gridChar n (-k) (y + rZ) := by
    simpa [sub_add_cancel] using
      Equiv.sum_comp (Equiv.subRight rZ)
        (fun y : Grid2D n ↦ (u y : ℂ) * gridChar n (-k) (y + rZ))
  calc ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
        ∑ x : Grid2D n, ((h r * u (x - rZ) : ℝ) : ℂ) * gridChar n (-k) x
      = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
          ((h r : ℂ) * ∑ x : Grid2D n, (u (x - rZ) : ℂ) * gridChar n (-k) x) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          push_cast
          ring
    _ = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
          ((h r : ℂ) * ∑ y : Grid2D n, (u y : ℂ) * gridChar n (-k) (y + rZ)) := by
          rw [hshift]
    _ = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
          ((h r : ℂ) * (gridChar n (-k) rZ * ∑ y : Grid2D n, (u y : ℂ) * gridChar n (-k) y)) := by
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [gridChar_add_right]
          ring
    _ = (h r : ℂ) * Complex.exp (-Complex.I *
          ((r.1 : ℂ) * ((gridAngle n k).1 : ℂ) + (r.2 : ℂ) * ((gridAngle n k).2 : ℂ))) *
          (((Fintype.card (Grid2D n) : ℂ))⁻¹ *
            ∑ y : Grid2D n, (u y : ℂ) * gridChar n (-k) y) := by
          rw [gridChar_neg_intCast]
          ring

/-- Uniform $\ell^1$-bound $|\widehat{h}(\theta)| \le \|h\|_{\ell^1(\mathbb{Z}^2)}$ on the PSF
Fourier symbol. -/
lemma norm_psfSymbol_le {h : ℤ × ℤ → ℝ} (hh : Summable h) (θ : ℝ × ℝ) :
    ‖psfSymbol h θ‖ ≤ ∑' r : ℤ × ℤ, |h r| := by
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hh.abs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) +
        (r.2 : ℂ) * (θ.2 : ℂ)))‖ = 1 := by
      have heq : -Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) + (r.2 : ℂ) * (θ.2 : ℂ)) =
          ((-(r.1 * θ.1 + r.2 * θ.2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  · congr 1
    ext r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) +
        (r.2 : ℂ) * (θ.2 : ℂ)))‖ = 1 := by
      have heq : -Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) + (r.2 : ℂ) * (θ.2 : ℂ)) =
          ((-(r.1 * θ.1 + r.2 * θ.2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]

/-- Young's discrete $\ell^1$--$\ell^2$ convolution bound
$\|K_N v\|_2 \le \|h\|_{\ell^1(\mathbb{Z}^2)}\,\|v\|_2$. -/
theorem normQ_two_periodicConv_le (n : ℕ) [NeZero n] {h : ℤ × ℤ → ℝ} (hh : Summable h)
    (v : Grid2D n → ℝ) :
    normQ 2 (periodicConv n h hh v) ≤ (∑' r : ℤ × ℤ, |h r|) * normQ 2 v := by
  let L1 : ℝ := ∑' r : ℤ × ℤ, |h r|
  have hL1_nn : 0 ≤ L1 := tsum_nonneg fun _ ↦ abs_nonneg _
  have hsq : normQ 2 (periodicConv n h hh v) ^ 2 ≤ (L1 * normQ 2 v) ^ 2 := by
    rw [← dft2D_plancherel, mul_pow, ← dft2D_plancherel, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [dft2D_periodicConv, Complex.normSq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) hL1_nn).mpr (norm_psfSymbol_le hh _)
  exact (sq_le_sq₀ (normQ_nonneg 2 _) (mul_nonneg hL1_nn (normQ_nonneg 2 _))).mp hsq

/-- Continuity and nonvanishing at the origin imply a uniform positive lower bound
$|\widehat{h}(\theta)| \ge \kappa > 0$ on a sublevel set $\lambda(\theta) \le \tau$. -/
theorem exists_pos_threshold_psfSymbol {h : ℤ × ℤ → ℝ} (hh : Summable h)
    (hh0 : psfSymbol h (0, 0) ≠ 0) :
    ∃ τ κ : ℝ, 0 < τ ∧ 0 < κ ∧ ∀ θ : ℝ × ℝ, gridLaplacianSymbol θ ≤ τ → κ ≤ ‖psfSymbol h θ‖ := by
  have hcont : Continuous (psfSymbol h) := by
    refine continuous_tsum (fun r ↦ ?_) hh.abs (fun r θ ↦ ?_)
    · exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (-Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) +
          (r.2 : ℂ) * (θ.2 : ℂ)))‖ = 1 := by
        have heq : -Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) + (r.2 : ℂ) * (θ.2 : ℂ)) =
            ((-(r.1 * θ.1 + r.2 * θ.2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
  have h0_pos : 0 < ‖psfSymbol h (0, 0)‖ := norm_pos_iff.mpr hh0
  let κ : ℝ := ‖psfSymbol h (0, 0)‖ / 2
  have hκ : 0 < κ := half_pos h0_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.norm.continuousAt (x := (0, 0))) κ hκ
  let τ : ℝ := min 1 ((2 / Real.pi ^ 2) * min (δ ^ 2) 1)
  have hτ : 0 < τ := by
    refine lt_min zero_lt_one (mul_pos (div_pos zero_lt_two (sq_pos_of_pos Real.pi_pos)) ?_)
    exact lt_min (sq_pos_of_pos hδ_pos) zero_lt_one
  refine ⟨τ, κ, hτ, hκ, fun θ hθ ↦ ?_⟩
  let ψ₁ : ℝ := toIocMod Real.two_pi_pos (-Real.pi) θ.1
  let ψ₂ : ℝ := toIocMod Real.two_pi_pos (-Real.pi) θ.2
  have hψ₁_mem : ψ₁ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hm := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) θ.1
    rw [Set.mem_Ioc] at hm ⊢
    exact ⟨hm.1, by linarith [hm.2]⟩
  have hψ₂_mem : ψ₂ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hm := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) θ.2
    rw [Set.mem_Ioc] at hm ⊢
    exact ⟨hm.1, by linarith [hm.2]⟩
  have hcos1 : Real.cos θ.1 = Real.cos ψ₁ := by
    have hdecomp : θ.1 = ψ₁ + (toIocDiv Real.two_pi_pos (-Real.pi) θ.1 : ℝ) * (2 * Real.pi) := by
      rw [← zsmul_eq_mul]
      exact (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ.1).symm
    rw [hdecomp, Real.cos_add_int_mul_two_pi]
  have hcos2 : Real.cos θ.2 = Real.cos ψ₂ := by
    have hdecomp : θ.2 = ψ₂ + (toIocDiv Real.two_pi_pos (-Real.pi) θ.2 : ℝ) * (2 * Real.pi) := by
      rw [← zsmul_eq_mul]
      exact (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ.2).symm
    rw [hdecomp, Real.cos_add_int_mul_two_pi]
  have hsym_eq : psfSymbol h θ = psfSymbol h (ψ₁, ψ₂) := by
    simp only [psfSymbol]
    congr 1
    ext r
    congr 1
    have hd1 : (θ.1 : ℂ) = (ψ₁ : ℂ) +
        (toIocDiv Real.two_pi_pos (-Real.pi) θ.1 : ℂ) * (2 * Real.pi) := by
      have hdecomp : θ.1 = ψ₁ + (toIocDiv Real.two_pi_pos (-Real.pi) θ.1 : ℝ) * (2 * Real.pi) := by
        rw [← zsmul_eq_mul]
        exact (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ.1).symm
      conv_lhs => rw [hdecomp]
      push_cast
      ring
    have hd2 : (θ.2 : ℂ) = (ψ₂ : ℂ) +
        (toIocDiv Real.two_pi_pos (-Real.pi) θ.2 : ℂ) * (2 * Real.pi) := by
      have hdecomp : θ.2 = ψ₂ + (toIocDiv Real.two_pi_pos (-Real.pi) θ.2 : ℝ) * (2 * Real.pi) := by
        rw [← zsmul_eq_mul]
        exact (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ.2).symm
      conv_lhs => rw [hdecomp]
      push_cast
      ring
    let m : ℤ := -(r.1 * toIocDiv Real.two_pi_pos (-Real.pi) θ.1 +
      r.2 * toIocDiv Real.two_pi_pos (-Real.pi) θ.2)
    have hexp_eq : -Complex.I * ((r.1 : ℂ) * (θ.1 : ℂ) + (r.2 : ℂ) * (θ.2 : ℂ)) =
        -Complex.I * ((r.1 : ℂ) * (ψ₁ : ℂ) + (r.2 : ℂ) * (ψ₂ : ℂ)) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hd1, hd2]
      dsimp only [m]
      push_cast
      ring
    rw [hexp_eq]
    exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, rfl⟩
  have hcos_quad : ∀ x : ℝ, x ∈ Set.Ioc (-Real.pi) Real.pi →
      (2 / Real.pi ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by
    intro x hx
    have habs_le : |x| / 2 ≤ Real.pi / 2 := by
      have : |x| ≤ Real.pi := abs_le.mpr ⟨hx.1.le, hx.2⟩
      linarith
    have hsin := Real.mul_le_sin (div_nonneg (abs_nonneg x) zero_le_two) habs_le
    have hcos_id : 1 - Real.cos x = 2 * Real.sin (|x| / 2) ^ 2 := by
      have h1 : Real.cos x = Real.cos (2 * (|x| / 2)) := by
        rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_abs]
      rw [h1, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (|x| / 2)]
    rw [hcos_id]
    have hsq : ((2 / Real.pi) * (|x| / 2)) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
          (div_nonneg (abs_nonneg x) zero_le_two)),
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (div_nonneg (abs_nonneg x) zero_le_two)
            (habs_le.trans (half_le_self Real.pi_pos.le)))]
        exact hsin)
    have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
    calc (2 / Real.pi ^ 2) * x ^ 2
        = (2 / Real.pi ^ 2) * |x| ^ 2 := by rw [habs2]
      _ = 2 * ((2 / Real.pi) * (|x| / 2)) ^ 2 := by field_simp [Real.pi_pos.ne']
      _ ≤ 2 * Real.sin (|x| / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_two
  have hquad1 := hcos_quad ψ₁ hψ₁_mem
  have hquad2 := hcos_quad ψ₂ hψ₂_mem
  have hlam_ge : (4 / Real.pi ^ 2) * (ψ₁ ^ 2 + ψ₂ ^ 2) ≤ gridLaplacianSymbol θ := by
    dsimp only [gridLaplacianSymbol]
    rw [hcos1, hcos2]
    have hdiv : (4 / Real.pi ^ 2) * (ψ₁ ^ 2 + ψ₂ ^ 2) =
        2 * ((2 / Real.pi ^ 2) * ψ₁ ^ 2 + (2 / Real.pi ^ 2) * ψ₂ ^ 2) := by ring
    linarith
  have hsum_sq_lt : ψ₁ ^ 2 + ψ₂ ^ 2 < δ ^ 2 := by
    have h1 : (4 / Real.pi ^ 2) * (ψ₁ ^ 2 + ψ₂ ^ 2) ≤ (2 / Real.pi ^ 2) * min (δ ^ 2) 1 :=
      hlam_ge.trans (hθ.trans (min_le_right _ _))
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have h2 : 2 * (ψ₁ ^ 2 + ψ₂ ^ 2) ≤ min (δ ^ 2) 1 := by
      nlinarith [div_mul_cancel₀ (4 : ℝ) hpi2.ne', div_mul_cancel₀ (2 : ℝ) hpi2.ne']
    have hmin_le : min (δ ^ 2) 1 ≤ δ ^ 2 := min_le_left _ _
    have hnn : 0 ≤ ψ₁ ^ 2 + ψ₂ ^ 2 := by positivity
    have hpos_d : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    linarith
  have hdist_lt : dist (ψ₁, ψ₂) (0, 0) < δ := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_lt ?_ ?_
    · exact abs_lt.mpr ⟨by nlinarith [sq_nonneg ψ₂, sq_pos_of_pos hδ_pos],
        by nlinarith [sq_nonneg ψ₂, sq_pos_of_pos hδ_pos]⟩
    · exact abs_lt.mpr ⟨by nlinarith [sq_nonneg ψ₁, sq_pos_of_pos hδ_pos],
        by nlinarith [sq_nonneg ψ₁, sq_pos_of_pos hδ_pos]⟩
  have hnear := hδ hdist_lt
  rw [Real.dist_eq, abs_lt] at hnear
  rw [hsym_eq]
  dsimp only [κ] at hnear ⊢
  linarith [hnear.1]

end FourierMultipliers

/-! ### 4. Proposition A.2: Dimension-Free Joint Coercivity for Periodic Deblurring -/

section PropositionA2

/-- Function space $\mathbb{R}^P$ equipped with the normalized $\ell^2$ norm
$\|u\|_2 = \bigl(\frac{1}{|P|} \sum_{i \in P} |u(i)|^2\bigr)^{1/2}$, matching the data space
norm of Subsection A.1. -/
@[ext]
structure NormalizedL2 (P : Type*) where
  /-- Underlying pixel-valued array. -/
  toFun : P → ℝ

instance {P : Type*} : Zero (NormalizedL2 P) := ⟨⟨0⟩⟩
instance {P : Type*} : Add (NormalizedL2 P) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance {P : Type*} : Neg (NormalizedL2 P) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance {P : Type*} : Sub (NormalizedL2 P) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance {P : Type*} : SMul ℕ (NormalizedL2 P) := ⟨fun n x ↦ ⟨n • x.toFun⟩⟩
instance {P : Type*} : SMul ℤ (NormalizedL2 P) := ⟨fun z x ↦ ⟨z • x.toFun⟩⟩
instance {P : Type*} : SMul ℝ (NormalizedL2 P) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

instance {P : Type*} : AddCommGroup (NormalizedL2 P) :=
  Function.Injective.addCommGroup NormalizedL2.toFun
    (fun _ _ h ↦ NormalizedL2.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {P : Type*} : Module ℝ (NormalizedL2 P) :=
  Function.Injective.module ℝ
    { toFun := NormalizedL2.toFun
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ NormalizedL2.ext h)
    (fun _ _ ↦ rfl)

noncomputable instance {P : Type*} [Fintype P] :
    Norm (NormalizedL2 P) := ⟨fun x ↦ normQ 2 x.toFun⟩

@[simp] lemma norm_normalizedL2 {P : Type*} [Fintype P] (x : NormalizedL2 P) :
    ‖x‖ = normQ 2 x.toFun := rfl

/-- Normed space core axioms for `NormalizedL2 P`. -/
theorem normalizedL2Core (P : Type*) [Fintype P] [Nonempty P] :
    NormedSpace.Core ℝ (NormalizedL2 P) where
  norm_eq_zero_iff x := by
    rw [norm_normalizedL2, normQ_eq_zero_iff two_pos]
    exact ⟨fun h ↦ NormalizedL2.ext h, fun h ↦ congr_arg NormalizedL2.toFun h⟩
  norm_nonneg x := normQ_nonneg 2 x.toFun
  norm_smul c x := by
    rw [norm_normalizedL2, norm_normalizedL2]
    change normQ 2 (c • x.toFun) = ‖c‖ * normQ 2 x.toFun
    rw [normQ_smul two_pos, Real.norm_eq_abs]
  norm_triangle x y := normQ_add_le (by norm_num : (1 : ℝ) ≤ 2) x.toFun y.toFun

noncomputable instance {P : Type*} [Fintype P] [Nonempty P] :
    NormedAddCommGroup (NormalizedL2 P) :=
  NormedAddCommGroup.ofCore (normalizedL2Core P)

noncomputable instance {P : Type*} [Fintype P] [Nonempty P] :
    NormedSpace ℝ (NormalizedL2 P) :=
  NormedSpace.ofCore (normalizedL2Core P)

/-- Periodic convolution operator $K_N \colon \mathbb{R}^{P_N} \to \text{NormalizedL2}(P_N)$
valued in the normalized $\ell^2$ space. -/
noncomputable def periodicConvNormalized (n : ℕ) [NeZero n] (h : ℤ × ℤ → ℝ) (hh : Summable h) :
    (Grid2D n → ℝ) →ₗ[ℝ] NormalizedL2 (Grid2D n) where
  toFun u := ⟨periodicConv n h hh u⟩
  map_add' u v := NormalizedL2.ext
    (funext fun i ↦ congr_fun (map_add (periodicConv n h hh) u v) i)
  map_smul' c u := NormalizedL2.ext
    (funext fun i ↦ congr_fun (map_smul (periodicConv n h hh) c u) i)

/-- **Proposition A.2**: For any pixel-scale PSF
$h \in \ell^1(\mathbb{Z}^2)$ with $\widehat{h}(0, 0) \ne 0$, there exist constants $C_J > 0$ and
$M_K > 0$ **independent of the grid size $N = n^2$ and of the reference image $z$** such that for
every $n \ge 1$ and every graph $G$ on $P_N = (\mathbb{Z}/n\mathbb{Z})^2$ containing the
nearest-neighbor grid edges, `JointCoercivity G Bc σ 2 (periodicConvNormalized n h hh) CJ MK`
holds. -/
theorem jointCoercivity_periodicConv {h : ℤ × ℤ → ℝ} (hh : Summable h)
    (hh0 : psfSymbol h (0, 0) ≠ 0) {Bc : ℝ} (hBc : 0 ≤ Bc) (σ : ℝ) :
    ∃ CJ MK : ℝ, 0 < CJ ∧ 0 < MK ∧
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Grid2D n)) [DecidableRel G.Adj],
        periodicGridGraph n ≤ G →
          JointCoercivity G Bc σ 2 (periodicConvNormalized n h hh) CJ MK := by
  classical
  obtain ⟨τ, κ, hτ, hκ, hbound⟩ := exists_pos_threshold_psfSymbol hh hh0
  let L1 : ℝ := ∑' r : ℤ × ℤ, |h r|
  have hL1_nn : 0 ≤ L1 := tsum_nonneg fun _ ↦ abs_nonneg _
  let MK : ℝ := max L1 1
  have hMK_pos : 0 < MK := zero_lt_one.trans_le (le_max_right _ _)
  let ωs : ℝ := minEdgeWeight Bc σ
  have hωs_pos : 0 < ωs := minEdgeWeight_pos Bc σ
  let A : ℝ := (1 + κ⁻¹ * MK) * Real.sqrt (2 / (τ * ωs))
  let CJ : ℝ := max (2 * κ⁻¹) (A ^ 2)
  have hCJ_pos : 0 < CJ :=
    lt_of_lt_of_le (mul_pos zero_lt_two (inv_pos.mpr hκ)) (le_max_left _ _)
  refine ⟨CJ, MK, hCJ_pos, hMK_pos, fun n _ G _ hG ↦ ?_⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨hCJ_pos, hMK_pos, ?_, ?_⟩
  · intro u
    rw [norm_normalizedL2]
    calc normQ 2 (periodicConv n h hh u)
        ≤ L1 * normQ 2 u := normQ_two_periodicConv_le n hh u
      _ ≤ MK * normQ 2 u := mul_le_mul_of_nonneg_right (le_max_left _ _) (normQ_nonneg 2 _)
  · intro u z
    rw [norm_normalizedL2]
    let isLow : Grid2D n → Prop := fun k ↦ gridLaplacianSymbol (gridAngle n k) ≤ τ
    let cL : Grid2D n → ℂ := fun k ↦ if isLow k then dft2D n u k else 0
    let cH : Grid2D n → ℂ := fun k ↦ if ¬isLow k then dft2D n u k else 0
    let uL : Grid2D n → ℝ := fun x ↦ (∑ k : Grid2D n, cL k * gridChar n k x).re
    let uH : Grid2D n → ℝ := fun x ↦ (∑ k : Grid2D n, cH k * gridChar n k x).re
    have hc_sum : ∀ k : Grid2D n, cL k + cH k = dft2D n u k := by
      intro k
      dsimp only [cL, cH]
      split_ifs <;> simp
    have hu_decomp : u = uL + uH := by
      ext x
      simp only [uL, uH, Pi.add_apply, ← Complex.add_re, ← Finset.sum_add_distrib, ← add_mul,
        hc_sum, ← dft2D_inversion, Complex.ofReal_re]
    have hcL_symm : ∀ k : Grid2D n, cL (-k) = star (cL k) := by
      intro k
      have hisLow_neg : isLow (-k) ↔ isLow k := by
        dsimp only [isLow]
        rw [gridLaplacianSymbol_gridAngle_neg]
      dsimp only [cL]
      by_cases hk : isLow k
      · have hk' : isLow (-k) := hisLow_neg.mpr hk
        simp only [hk', hk, ↓reduceIte, dft2D_neg]
      · have hk' : ¬isLow (-k) := mt hisLow_neg.mp hk
        simp only [hk', hk, ↓reduceIte, star_zero]
    have huL_ofReal : ∀ x : Grid2D n,
        ((uL x : ℝ) : ℂ) = ∑ k : Grid2D n, cL k * gridChar n k x := by
      intro x
      let S : ℂ := ∑ k : Grid2D n, cL k * gridChar n k x
      have hconj : star S = S := by
        have hswap : ∑ k : Grid2D n, cL (-k) * gridChar n (-k) x =
            ∑ k : Grid2D n, cL k * gridChar n k x :=
          Equiv.sum_comp (Equiv.neg (Grid2D n)) (fun k : Grid2D n ↦ cL k * gridChar n k x)
        calc star S = ∑ k : Grid2D n, star (cL k) * star (gridChar n k x) := by
              simp only [S, star_sum, star_mul']
          _ = ∑ k : Grid2D n, cL (-k) * gridChar n (-k) x := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hcL_symm, star_gridChar]
          _ = S := hswap
      have hre : (S.re : ℂ) = S := Complex.conj_eq_iff_re.mp hconj
      exact hre
    have hdft_uL : ∀ k : Grid2D n, dft2D n uL k = cL k := by
      intro k
      simp only [dft2D, huL_ofReal]
      calc ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
            ∑ x : Grid2D n, (∑ m : Grid2D n, cL m * gridChar n m x) * gridChar n (-k) x
          = ((Fintype.card (Grid2D n) : ℂ))⁻¹ *
              ∑ m : Grid2D n, cL m * ∑ x : Grid2D n, gridChar n m x * star (gridChar n k x) := by
              congr 1
              conv_lhs =>
                arg 2; ext x
                rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [star_gridChar]
              ring
        _ = cL k := by
              simp_rw [sum_gridChar_mul_star]
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                Fintype.card_prod, Nat.cast_mul]
              field_simp [hn0]
    have hdft_uH : ∀ k : Grid2D n, dft2D n uH k = cH k := by
      intro k
      have huH_eq : uH = u - uL := eq_sub_of_add_eq' hu_decomp.symm
      rw [huH_eq]
      have hdft_sub : dft2D n (u - uL) k = dft2D n u k - dft2D n uL k := by
        simp only [dft2D, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
          Finset.sum_sub_distrib, mul_sub]
      rw [hdft_sub, hdft_uL]
      exact (eq_sub_of_add_eq' (hc_sum k)).symm
    have hlow_bound : κ * normQ 2 uL ≤ normQ 2 (periodicConv n h hh uL) := by
      have hsq : (κ * normQ 2 uL) ^ 2 ≤ normQ 2 (periodicConv n h hh uL) ^ 2 := by
        rw [mul_pow, ← dft2D_plancherel, ← dft2D_plancherel, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [dft2D_periodicConv, Complex.normSq_mul, hdft_uL]
        dsimp only [cL]
        by_cases hk : isLow k
        · simp only [hk, ↓reduceIte]
          refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
          rw [Complex.normSq_eq_norm_sq]
          exact (sq_le_sq₀ hκ.le (norm_nonneg _)).mpr (hbound (gridAngle n k) hk)
        · simp [hk]
      exact (sq_le_sq₀ (mul_nonneg hκ.le (normQ_nonneg 2 _)) (normQ_nonneg 2 _)).mp hsq
    have huL_le : normQ 2 uL ≤
        κ⁻¹ * normQ 2 (periodicConv n h hh u) + κ⁻¹ * MK * normQ 2 uH := by
      have hKu_split : periodicConv n h hh uL =
          periodicConv n h hh u - periodicConv n h hh uH := by
        have : uL = u - uH := eq_sub_of_add_eq hu_decomp.symm
        rw [this, map_sub]
      have hKuL_le : normQ 2 (periodicConv n h hh uL) ≤
          normQ 2 (periodicConv n h hh u) + MK * normQ 2 uH := by
        rw [hKu_split, sub_eq_add_neg]
        calc normQ 2 (periodicConv n h hh u + -periodicConv n h hh uH)
            ≤ normQ 2 (periodicConv n h hh u) + normQ 2 (-periodicConv n h hh uH) :=
              normQ_add_le (by norm_num : (1 : ℝ) ≤ 2) _ _
          _ = normQ 2 (periodicConv n h hh u) + normQ 2 (periodicConv n h hh uH) := by
              rw [normQ_neg]
          _ ≤ normQ 2 (periodicConv n h hh u) + L1 * normQ 2 uH :=
              add_le_add_right (normQ_two_periodicConv_le n hh uH)
                (normQ 2 (periodicConv n h hh u))
          _ ≤ normQ 2 (periodicConv n h hh u) + MK * normQ 2 uH :=
              add_le_add_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (normQ_nonneg 2 _))
                (normQ 2 (periodicConv n h hh u))
      calc normQ 2 uL = κ⁻¹ * (κ * normQ 2 uL) := by
            rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
        _ ≤ κ⁻¹ * normQ 2 (periodicConv n h hh uL) :=
            mul_le_mul_of_nonneg_left hlow_bound (inv_nonneg.mpr hκ.le)
        _ ≤ κ⁻¹ * (normQ 2 (periodicConv n h hh u) + MK * normQ 2 uH) :=
            mul_le_mul_of_nonneg_left hKuL_le (inv_nonneg.mpr hκ.le)
        _ = κ⁻¹ * normQ 2 (periodicConv n h hh u) + κ⁻¹ * MK * normQ 2 uH := by ring
    have hhigh_sq : τ * normQ 2 uH ^ 2 ≤
        (2 / ωs) * (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) := by
      have hspec : τ * normQ 2 uH ^ 2 ≤ normInner (periodicGridLaplacian n u) u := by
        rw [← dft2D_plancherel, normInner_periodicGridLaplacian_eq_dft2D, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hdft_uH]
        dsimp only [cH]
        by_cases hk : isLow k
        · simp only [hk, ↓reduceIte, not_true_eq_false, Complex.normSq_zero, mul_zero]
          exact mul_nonneg (gridLaplacianSymbol_nonneg _) (Complex.normSq_nonneg _)
        · simp only [hk, ↓reduceIte, not_false_eq_true]
          have hgt : τ ≤ gridLaplacianSymbol (gridAngle n k) := le_of_not_ge hk
          exact mul_le_mul_of_nonneg_right hgt (Complex.normSq_nonneg _)
      have hdir : normInner (periodicGridLaplacian n u) u ≤
          (2 / ωs) * normInner (gaussianLaplacian G Bc σ z u) u := by
        calc normInner (periodicGridLaplacian n u) u
            ≤ 2 * normInner (graphLaplacian (unitGraphWeight G) u) u :=
              normInner_periodicGridLaplacian_le_two_mul n hG u
          _ = (2 / ωs) * (ωs * normInner (graphLaplacian (unitGraphWeight G) u) u) := by
              field_simp [hωs_pos.ne']
          _ ≤ (2 / ωs) * normInner (gaussianLaplacian G Bc σ z u) u :=
              mul_le_mul_of_nonneg_left
                (dirichletForm_ge_minEdgeWeight G hBc σ z u) (by positivity)
      have hcs : normInner (gaussianLaplacian G Bc σ z u) u ≤
          normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u :=
        (le_abs_self _).trans (abs_normInner_le _ _)
      exact hspec.trans (hdir.trans (mul_le_mul_of_nonneg_left hcs (by positivity)))
    have hhigh_bound : normQ 2 uH ≤
        Real.sqrt (2 / (τ * ωs)) *
          Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) := by
      have hsq : normQ 2 uH ^ 2 ≤
          (2 / (τ * ωs)) * (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) := by
        have h1 : normQ 2 uH ^ 2 = τ⁻¹ * (τ * normQ 2 uH ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
        rw [h1]
        calc τ⁻¹ * (τ * normQ 2 uH ^ 2)
            ≤ τ⁻¹ * ((2 / ωs) * (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u)) :=
              mul_le_mul_of_nonneg_left hhigh_sq (inv_nonneg.mpr hτ.le)
          _ = (2 / (τ * ωs)) * (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) := by
              ring
      calc normQ 2 uH = Real.sqrt (normQ 2 uH ^ 2) :=
            (Real.sqrt_sq (normQ_nonneg 2 _)).symm
        _ ≤ Real.sqrt ((2 / (τ * ωs)) *
              (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u)) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (2 / (τ * ωs)) *
              Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) :=
            Real.sqrt_mul (by positivity) _
    have hu_le : normQ 2 u ≤
        κ⁻¹ * normQ 2 (periodicConv n h hh u) +
          A * Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) := by
      calc normQ 2 u = normQ 2 (uL + uH) := by rw [← hu_decomp]
        _ ≤ normQ 2 uL + normQ 2 uH :=
            normQ_add_le (by norm_num : (1 : ℝ) ≤ 2) uL uH
        _ ≤ (κ⁻¹ * normQ 2 (periodicConv n h hh u) + κ⁻¹ * MK * normQ 2 uH) + normQ 2 uH :=
            add_le_add_left huL_le (normQ 2 uH)
        _ = κ⁻¹ * normQ 2 (periodicConv n h hh u) + (1 + κ⁻¹ * MK) * normQ 2 uH := by ring
        _ ≤ κ⁻¹ * normQ 2 (periodicConv n h hh u) +
              (1 + κ⁻¹ * MK) * (Real.sqrt (2 / (τ * ωs)) *
                Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u)) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_left hhigh_bound (by positivity))
              (κ⁻¹ * normQ 2 (periodicConv n h hh u))
        _ = κ⁻¹ * normQ 2 (periodicConv n h hh u) +
              A * Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) := by
            dsimp only [A]; ring
    have hamgm : A * Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) ≤
        (1 / 2 : ℝ) * normQ 2 u +
          (1 / 2 : ℝ) * (A ^ 2 * normQ 2 (gaussianLaplacian G Bc σ z u)) := by
      have hsq_ge : 0 ≤ (A * Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u)) -
          Real.sqrt (normQ 2 u)) ^ 2 := sq_nonneg _
      have hsqrt_prod : Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u) * normQ 2 u) =
          Real.sqrt (normQ 2 (gaussianLaplacian G Bc σ z u)) * Real.sqrt (normQ 2 u) :=
        Real.sqrt_mul (normQ_nonneg 2 _) _
      rw [hsqrt_prod]
      nlinarith [Real.sq_sqrt (normQ_nonneg 2 (gaussianLaplacian G Bc σ z u)),
        Real.sq_sqrt (normQ_nonneg 2 u)]
    have hfinal : normQ 2 u ≤
        2 * κ⁻¹ * normQ 2 (periodicConv n h hh u) +
          A ^ 2 * normQ 2 (gaussianLaplacian G Bc σ z u) := by
      linarith
    calc normQ 2 u
        ≤ 2 * κ⁻¹ * normQ 2 (periodicConv n h hh u) +
            A ^ 2 * normQ 2 (gaussianLaplacian G Bc σ z u) := hfinal
      _ ≤ CJ * normQ 2 (periodicConv n h hh u) +
            CJ * normQ 2 (gaussianLaplacian G Bc σ z u) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (normQ_nonneg 2 _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (normQ_nonneg 2 _))
      _ = CJ * (normQ 2 (periodicConv n h hh u) +
            normQ 2 (gaussianLaplacian G Bc σ z u)) := by ring

end PropositionA2

/-! ### 5. Non-Degenerate Intended-Domain Inhabitation Witnesses -/

section IntendedDomainWitnesses

/-- Five-point symmetric pixel-scale smoothing PSF on $\mathbb{Z}^2$:
$h(0, 0) = 1/2$, $h(\pm 1, 0) = h(0, \pm 1) = 1/8$, and $h(r) = 0$ elsewhere. -/
noncomputable def smoothingPSF5 (r : ℤ × ℤ) : ℝ :=
  if r = (0, 0) then (1 / 2 : ℝ)
  else if r = (1, 0) ∨ r = (-1, 0) ∨ r = (0, 1) ∨ r = (0, -1) then (1 / 8 : ℝ)
  else 0

private def smoothingPSF5Support : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}

lemma summable_smoothingPSF5 : Summable smoothingPSF5 := by
  refine summable_of_ne_finset_zero (s := smoothingPSF5Support) fun r hr ↦ ?_
  simp only [smoothingPSF5Support, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  simp only [smoothingPSF5, hr.1, ↓reduceIte, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, or_self]

lemma psfSymbol_smoothingPSF5_zero : psfSymbol smoothingPSF5 (0, 0) = 1 := by
  simp only [psfSymbol]
  rw [tsum_eq_sum (s := smoothingPSF5Support)]
  · simp [smoothingPSF5Support, smoothingPSF5]
    norm_num
  · intro r hr
    simp only [smoothingPSF5Support, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [smoothingPSF5, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]

lemma psfSymbol_smoothingPSF5_zero_ne : psfSymbol smoothingPSF5 (0, 0) ≠ 0 := by
  rw [psfSymbol_smoothingPSF5_zero]
  exact one_ne_zero

/-- Non-constant $[0, 1]$-valued piecewise-constant step phantom on the $4 \times 4$ periodic
pixel grid $P_{16} = (\mathbb{Z}/4\mathbb{Z})^2$: $u_{\mathrm{gt}}(x_1, x_2) = 1$ for
$x_1 \in \{0, 1\}$ and $0$ for $x_1 \in \{2, 3\}$. -/
noncomputable def stepPhantom4 (x : Grid2D 4) : ℝ :=
  if x.1.val < 2 then 1 else 0

lemma stepPhantom4_mem_Icc (x : Grid2D 4) : stepPhantom4 x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [stepPhantom4]
  split_ifs <;> norm_num

lemma stepPhantom4_ne_zero : stepPhantom4 ≠ 0 := by
  intro h0
  have hval : stepPhantom4 (0, 0) = 0 := congr_fun h0 (0, 0)
  simp [stepPhantom4] at hval

lemma periodicConv_smoothingPSF5_stepPhantom4_ne :
    periodicConv 4 smoothingPSF5 summable_smoothingPSF5 stepPhantom4 ≠ stepPhantom4 := by
  intro heq
  have hval := congr_fun heq ((0 : ZMod 4), (0 : ZMod 4))
  simp only [periodicConv, LinearMap.coe_mk, AddHom.coe_mk] at hval
  rw [tsum_eq_sum (s := smoothingPSF5Support)] at hval
  · dsimp only [smoothingPSF5Support] at hval
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hval
    have h00 : smoothingPSF5 (0, 0) = 1 / 2 := by simp [smoothingPSF5]
    have h10 : smoothingPSF5 (1, 0) = 1 / 8 := by simp [smoothingPSF5]
    have hm10 : smoothingPSF5 (-1, 0) = 1 / 8 := by simp [smoothingPSF5]
    have h01 : smoothingPSF5 (0, 1) = 1 / 8 := by simp [smoothingPSF5]
    have h0m1 : smoothingPSF5 (0, -1) = 1 / 8 := by simp [smoothingPSF5]
    have hs00 : stepPhantom4 ((0, 0) - ((0 : ZMod 4), (0 : ZMod 4))) = 1 := by
      simp [stepPhantom4]
    have hs10 : stepPhantom4 ((0, 0) - ((1 : ZMod 4), (0 : ZMod 4))) = 0 := by
      simp [stepPhantom4]
    have hsm10 : stepPhantom4 ((0, 0) - ((-1 : ZMod 4), (0 : ZMod 4))) = 1 := by
      change (if ((0 : ZMod 4) - (-1 : ZMod 4)).val ≤ 1 then (1 : ℝ) else 0) = 1
      split_ifs with h
      · rfl
      · exact absurd (by decide : ((0 : ZMod 4) - (-1 : ZMod 4)).val ≤ 1) h
    have hs01 : stepPhantom4 ((0, 0) - ((0 : ZMod 4), (1 : ZMod 4))) = 1 := by
      simp [stepPhantom4]
    have hs0m1 : stepPhantom4 ((0, 0) - ((0 : ZMod 4), (-1 : ZMod 4))) = 1 := by
      simp [stepPhantom4]
    have hstep0 : stepPhantom4 (0, 0) = 1 := by simp [stepPhantom4]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at hval
    rw [h00, h10, hm10, h01, h0m1, hs00, hs10, hsm10, hs01, hs0m1, hstep0] at hval
    norm_num at hval
  · intro r hr
    simp only [smoothingPSF5Support, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [smoothingPSF5, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]

/-- Joint non-degenerate intended-domain inhabitation on $P_{16} = (\mathbb{Z}/4\mathbb{Z})^2$:
the five-point periodic deblurring operator $K_{16} u = h * u$ and noiseless blurred datum
$y = K_{16} u_{\mathrm{gt}}$ of the non-constant $[0, 1]$-valued edge phantom `stepPhantom4`
simultaneously satisfy `IsConsistent` and `JointCoercivity` (for $q = 2$, $B_{\mathrm{c}} = 1$,
$\sigma = 1/10$). -/
theorem intendedDomain_consistent_and_jointCoercive_periodic4 :
    let K := periodicConvNormalized 4 smoothingPSF5 summable_smoothingPSF5
    let y := K stepPhantom4
    IsConsistent K y 1 ∧
      ∃ CJ MK : ℝ, JointCoercivity (periodicGridGraph 4) 1 (1 / 10) 2 K CJ MK := by
  classical
  refine ⟨⟨zero_lt_one, stepPhantom4, rfl,
    normQ_le_one_of_mem_Icc two_pos stepPhantom4_mem_Icc⟩, ?_⟩
  obtain ⟨CJ, MK, _, _, hJC⟩ :=
    jointCoercivity_periodicConv summable_smoothingPSF5 psfSymbol_smoothingPSF5_zero_ne
      zero_le_one (1 / 10)
  exact ⟨CJ, MK, hJC 4 (periodicGridGraph 4) le_rfl⟩

end IntendedDomainWitnesses

end Papers.arxiv_2607_17313
