module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Jain, Y. M. Borse, R. Barabde, "On
   main eigenvalues of zero-divisor graphs of reduced rings", arXiv:2604.26603,
   https://arxiv.org/abs/2604.26603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import Papers.arxiv_2604_26603.BipartiteSubgraph

import Mathlib.Analysis.Real.Sqrt

/-!
# Support-Subset Blow-Up Quotient and Generalized Golden Eigenbasis

This module builds the spectral infrastructure needed to prove Sonawane's (2025) full
spectral characterization and LaGrange's Boolean-case remark directly under standard Lean axioms:

## Main declarations

- `genGoldenRatio`, `genGoldenConj`, `genGoldenPow`: the generalized golden ratio
  $\phi = (1 + \sqrt{4\alpha - 3})/2$, its conjugate $\xi = (1 - \sqrt{4\alpha - 3})/2$, and
  the eigenvalues $\phi^i \xi^{n-i}$ ($0 \le i \le n$), with positivity, nonvanishing, and
  distinctness lemmas for $\alpha > 1$.
- `supportSet`, `zeroDivisorSigmaEquiv`, `subsetQuotient`: factoring $\Gamma(\mathbb{F}_m^n)$
  as a blow-up of nonempty proper support subsets $S \subsetneq [n]$ into independent sets of
  size $(m - 1)^{|S|}$, reducing $\chi_{\Gamma(\mathbb{F}_m^n)}(X)$ to $\chi_M(X)$ times a
  power of $X$ via `Matrix.charpoly_blockEquitableMatrix`.
- `fullSubsetOp`, `prodVec`, `eigenProdVec`: Kronecker tensor-power diagonalization of the full
  subset operator via `genFibMatrix α`, producing a linearly independent eigenbasis of
  $\mathbb{R}^{\mathcal{P}([n])}$.

## Source correspondence

Supports the spectral decomposition and Theorem `\label{spectS}` (Sonawane 2025) together with
LaGrange's Boolean-case remark in Section 1 (L139–145) of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`).

## Formalization Notes

None in this support module (the Boolean $m = 2$ zero-eigenvalue discrepancy in `\label{spectS}` is
recorded in `FullSpectrum.lean` and `README.md#formalization-notes`).

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_26603

/-! ### 1. Generalized Golden Ratio $\phi$, Conjugate $\xi$, and Eigenvalue Powers -/

section GenGoldenRatio

/-- The generalized golden ratio $\phi = \frac{1 + \sqrt{4\alpha - 3}}{2}$. -/
noncomputable def genGoldenRatio (α : ℝ) : ℝ :=
  (1 + Real.sqrt (4 * α - 3)) / 2

/-- The conjugate root $\xi = \frac{1 - \sqrt{4\alpha - 3}}{2}$ of $X^2 - X - (\alpha - 1)$. -/
noncomputable def genGoldenConj (α : ℝ) : ℝ :=
  (1 - Real.sqrt (4 * α - 3)) / 2

theorem genGoldenRatio_def (α : ℝ) :
    genGoldenRatio α = (1 + Real.sqrt (4 * α - 3)) / 2 := rfl

theorem genGoldenConj_def (α : ℝ) :
    genGoldenConj α = (1 - Real.sqrt (4 * α - 3)) / 2 := rfl

/-- Sum of the roots $\phi + \xi = 1$. -/
@[simp]
theorem genGoldenRatio_add_genGoldenConj (α : ℝ) :
    genGoldenRatio α + genGoldenConj α = 1 := by
  rw [genGoldenRatio_def, genGoldenConj_def]
  ring

/-- Product of the roots $\phi \xi = -(\alpha - 1)$ for $\alpha \ge 1$. -/
theorem genGoldenRatio_mul_genGoldenConj {α : ℝ} (hα : 1 ≤ α) :
    genGoldenRatio α * genGoldenConj α = -(α - 1) := by
  rw [genGoldenRatio_def, genGoldenConj_def]
  have hsq : Real.sqrt (4 * α - 3) ^ 2 = 4 * α - 3 := Real.sq_sqrt (by linarith)
  linarith

/-- Quadratic relation $\phi^2 = \phi + (\alpha - 1)$ for $\alpha \ge 1$. -/
theorem genGoldenRatio_sq {α : ℝ} (hα : 1 ≤ α) :
    genGoldenRatio α ^ 2 = genGoldenRatio α + (α - 1) := by
  have hsum := genGoldenRatio_add_genGoldenConj α
  have hmul := genGoldenRatio_mul_genGoldenConj hα
  linear_combination (genGoldenRatio α) * hsum - hmul

/-- Quadratic relation $\xi^2 = \xi + (\alpha - 1)$ for $\alpha \ge 1$. -/
theorem genGoldenConj_sq {α : ℝ} (hα : 1 ≤ α) :
    genGoldenConj α ^ 2 = genGoldenConj α + (α - 1) := by
  have hsum := genGoldenRatio_add_genGoldenConj α
  have hmul := genGoldenRatio_mul_genGoldenConj hα
  linear_combination (genGoldenConj α) * hsum - hmul

/-- For $\alpha > 1$, $\phi > 1$. -/
theorem genGoldenRatio_gt_one {α : ℝ} (hα : 1 < α) : 1 < genGoldenRatio α := by
  rw [genGoldenRatio_def]
  have hsqrt : 1 < Real.sqrt (4 * α - 3) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith

/-- For $\alpha > 1$, $\phi > 0$. -/
theorem genGoldenRatio_pos {α : ℝ} (hα : 1 < α) : 0 < genGoldenRatio α :=
  lt_trans zero_lt_one (genGoldenRatio_gt_one hα)

/-- For $\alpha > 1$, $\phi \neq 0$. -/
theorem genGoldenRatio_ne_zero {α : ℝ} (hα : 1 < α) : genGoldenRatio α ≠ 0 :=
  (genGoldenRatio_pos hα).ne'

/-- For $\alpha > 1$, $\xi < 0$. -/
theorem genGoldenConj_neg {α : ℝ} (hα : 1 < α) : genGoldenConj α < 0 := by
  have hsum := genGoldenRatio_add_genGoldenConj α
  have hphi := genGoldenRatio_gt_one hα
  linarith

/-- For $\alpha > 1$, $\xi \neq 0$. -/
theorem genGoldenConj_ne_zero {α : ℝ} (hα : 1 < α) : genGoldenConj α ≠ 0 :=
  (genGoldenConj_neg hα).ne

/-- Conjugate root identity $\xi = -(\alpha - 1) \phi^{-1}$ for $\alpha > 1$. -/
theorem genGoldenConj_eq_neg_div_genGoldenRatio {α : ℝ} (hα : 1 < α) :
    genGoldenConj α = -(α - 1) / genGoldenRatio α := by
  have hphi : genGoldenRatio α ≠ 0 := genGoldenRatio_ne_zero hα
  exact (eq_div_iff hphi).mpr (by
    rw [mul_comm]
    exact genGoldenRatio_mul_genGoldenConj hα.le)

/-- For $\alpha > 1$, $|\xi| = \phi - 1 < \phi$. -/
theorem abs_genGoldenConj_lt_genGoldenRatio {α : ℝ} (hα : 1 < α) :
    |genGoldenConj α| < genGoldenRatio α := by
  have hneg := genGoldenConj_neg hα
  have hsum := genGoldenRatio_add_genGoldenConj α
  rw [abs_of_neg hneg]
  linarith

/-- The eigenvalue power $\phi^i \xi^{n - i}$ associated with index $i \le n$. -/
noncomputable def genGoldenPow (α : ℝ) (n i : ℕ) : ℝ :=
  genGoldenRatio α ^ i * genGoldenConj α ^ (n - i)

theorem genGoldenPow_def (α : ℝ) (n i : ℕ) :
    genGoldenPow α n i = genGoldenRatio α ^ i * genGoldenConj α ^ (n - i) := rfl

/-- For $\alpha > 1$, every eigenvalue power $\phi^i \xi^{n - i}$ is nonzero. -/
theorem genGoldenPow_ne_zero {α : ℝ} (hα : 1 < α) (n i : ℕ) : genGoldenPow α n i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (genGoldenRatio_ne_zero hα))
    (pow_ne_zero _ (genGoldenConj_ne_zero hα))

/-- For $\alpha > 1$ and $i < j \le n$, $|\phi^i \xi^{n - i}| < |\phi^j \xi^{n - j}|$. -/
theorem abs_genGoldenPow_lt_of_lt {α : ℝ} (hα : 1 < α) {n i j : ℕ} (hij : i < j)
    (hjn : j ≤ n) :
    |genGoldenPow α n i| < |genGoldenPow α n j| := by
  rw [genGoldenPow_def, genGoldenPow_def, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow,
    abs_of_pos (genGoldenRatio_pos hα)]
  have hj_eq : j = i + (j - i) := by omega
  have hni_eq : n - i = (n - j) + (j - i) := by omega
  conv_lhs => rw [hni_eq, pow_add]
  conv_rhs =>
    lhs
    rw [hj_eq, pow_add]
  have hbase : |genGoldenConj α| ^ (j - i) < genGoldenRatio α ^ (j - i) :=
    pow_lt_pow_left₀ (abs_genGoldenConj_lt_genGoldenRatio hα) (abs_nonneg _) (by omega)
  have hcoeff : 0 < genGoldenRatio α ^ i * |genGoldenConj α| ^ (n - j) :=
    mul_pos (pow_pos (genGoldenRatio_pos hα) i) (pow_pos (abs_pos.mpr (genGoldenConj_ne_zero hα)) _)
  calc
    genGoldenRatio α ^ i * (|genGoldenConj α| ^ (n - j) * |genGoldenConj α| ^ (j - i))
      = (genGoldenRatio α ^ i * |genGoldenConj α| ^ (n - j)) * |genGoldenConj α| ^ (j - i) := by
        ring
    _ < (genGoldenRatio α ^ i * |genGoldenConj α| ^ (n - j)) * genGoldenRatio α ^ (j - i) :=
        mul_lt_mul_of_pos_left hbase hcoeff
    _ = genGoldenRatio α ^ i * genGoldenRatio α ^ (j - i) * |genGoldenConj α| ^ (n - j) := by
        ring

/-- For $\alpha > 1$, the map $i \mapsto \phi^i \xi^{n - i}$ is injective on $\{0, \dots, n\}$. -/
theorem genGoldenPow_injOn {α : ℝ} (hα : 1 < α) (n : ℕ) :
    Set.InjOn (genGoldenPow α n) (Set.Iic n) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hlt' := abs_genGoldenPow_lt_of_lt hα hlt hj
    rw [heq] at hlt'
    exact lt_irrefl _ hlt'
  · rfl
  · exfalso
    have hgt' := abs_genGoldenPow_lt_of_lt hα hgt hi
    rw [heq] at hgt'
    exact lt_irrefl _ hgt'

end GenGoldenRatio

/-! ### 2. Support-Subset Blow-Up Quotient of $\Gamma(\mathbb{F}_m^n)$ -/

section SupportBlowUp

/-- The type of nonempty proper support subsets $S \subsetneq \mathrm{Fin}\,n$. -/
def supportSet (n : ℕ) : Type :=
  {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ}

/-- Decidable equality on `supportSet n`. -/
instance instDecidableEqSupportSet (n : ℕ) : DecidableEq (supportSet n) :=
  inferInstanceAs (DecidableEq {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ})

/-- Finiteness instance on `supportSet n`. -/
instance instFintypeSupportSet (n : ℕ) : Fintype (supportSet n) :=
  inferInstanceAs (Fintype {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ})

/-- Number of nonempty proper subsets of $\mathrm{Fin}\,n$ for $n \ge 1$ is $2^n - 2$. -/
theorem card_supportSet {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (supportSet n) = 2 ^ n - 2 := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : (Finset.univ : Finset (Fin n)).card = 0 := by rw [← h, Finset.card_empty]
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  let e : supportSet n ≃ ((Finset.univ : Finset (Finset (Fin n))).erase ∅).erase Finset.univ :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_erase.mpr ⟨S.2.2, Finset.mem_erase.mpr
        ⟨Finset.nonempty_iff_ne_empty.mp S.2.1, Finset.mem_univ S.1⟩⟩⟩
      invFun := fun S ↦ ⟨S.1, Finset.nonempty_iff_ne_empty.mpr
        (Finset.mem_erase.mp (Finset.mem_erase.mp S.2).2).1,
        (Finset.mem_erase.mp S.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  omega

/-- The nonempty proper support `{r : Fin n | a r ≠ 0}` of a nonzero zero-divisor `a`. -/
def supportOf {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (a : Ring.nonZeroZeroDivisors (Fin n → F)) : supportSet n :=
  ⟨Finset.univ.filter fun r : Fin n ↦ a.1 r ≠ 0, by
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_nonZeroZeroDivisors_pi_iff.mp a.2
    refine ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩, fun h ↦ ?_⟩
    have hq' := Finset.mem_filter.mp (h ▸ Finset.mem_univ q)
    exact hq'.2 hq⟩

theorem supportOf_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (a : Ring.nonZeroZeroDivisors (Fin n → F)) :
    (supportOf a).1 = Finset.univ.filter fun r : Fin n ↦ a.1 r ≠ 0 := rfl

@[simp]
theorem mem_supportOf_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (a : Ring.nonZeroZeroDivisors (Fin n → F)) (r : Fin n) :
    r ∈ (supportOf a).1 ↔ a.1 r ≠ 0 := by
  simp [supportOf_def]

/-- Adjacency in $\Gamma(\mathbb{F}_m^n)$ holds iff the supports of the two vertices are
disjoint. -/
theorem zeroDivisorGraph_adj_iff_disjoint_support {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (a b : Ring.nonZeroZeroDivisors (Fin n → F)) :
    (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a b ↔
      Disjoint (supportOf a).1 (supportOf b).1 := by
  rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne, Finset.disjoint_left]
  refine ⟨fun ⟨_, hmul⟩ r hra hrb ↦ ?_, fun hdisj ↦ ⟨fun heq ↦ ?_, funext fun r ↦ ?_⟩⟩
  · have har : a.1 r ≠ 0 := (mem_supportOf_iff a r).mp hra
    have hbr : b.1 r ≠ 0 := (mem_supportOf_iff b r).mp hrb
    exact mul_ne_zero har hbr (congrFun hmul r)
  · obtain ⟨r, hr⟩ := (supportOf a).2.1
    have hrb : r ∈ (supportOf b).1 := (mem_supportOf_iff b r).mpr
      (heq ▸ (mem_supportOf_iff a r).mp hr)
    exact hdisj hr hrb
  · by_cases har : a.1 r = 0
    · simp [har]
    · have hbr : b.1 r = 0 := by
        by_contra hbr0
        exact hdisj ((mem_supportOf_iff a r).mpr har) ((mem_supportOf_iff b r).mpr hbr0)
      simp [hbr]

private lemma sigma_fun_heq {α β : Type*} {p q : Finset α} (hpq : p = q)
    (f : p → β) (g : q → β)
    (h : ∀ a (hp : a ∈ p) (hq : a ∈ q), f ⟨a, hp⟩ = g ⟨a, hq⟩) : HEq f g := by
  subst hpq
  exact heq_of_eq (funext fun ⟨a, ha⟩ ↦ h a ha ha)

/-- Equivalence between $V(\Gamma(\mathbb{F}_m^n))$ and $\Sigma_{S \in \mathcal{P}^*([n])}
\mathrm{Fin}((m - 1)^{|S|})$. -/
noncomputable def zeroDivisorSigmaEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    Ring.nonZeroZeroDivisors (Fin n → F) ≃
      Σ S : supportSet n, Fin ((Fintype.card F - 1) ^ S.1.card) :=
  let e₁ : Ring.nonZeroZeroDivisors (Fin n → F) ≃
      Σ S : supportSet n, (S.1 → {c : F // c ≠ 0}) :=
    { toFun := fun a ↦ ⟨supportOf a, fun ⟨r, hr⟩ ↦ ⟨a.1 r, (mem_supportOf_iff a r).mp hr⟩⟩
      invFun := fun p ↦
        ⟨fun r ↦ if hr : r ∈ p.1.1 then (p.2 ⟨r, hr⟩).1 else 0, by
          rw [mem_nonZeroZeroDivisors_pi_iff]
          obtain ⟨q, hq⟩ := p.1.2.1
          have hex : ∃ r : Fin n, r ∉ p.1.1 := by
            by_contra hno
            push Not at hno
            exact p.1.2.2 (Finset.eq_univ_iff_forall.mpr hno)
          obtain ⟨r₀, hr₀⟩ := hex
          exact ⟨⟨q, by simp [hq, (p.2 ⟨q, hq⟩).2]⟩, ⟨r₀, by simp [hr₀]⟩⟩⟩
      left_inv := fun a ↦ by
        ext r
        dsimp only
        by_cases hr : r ∈ (supportOf a).1
        · simp [hr]
        · have ha0 : a.1 r = 0 := not_not.mp ((mem_supportOf_iff a r).not.mp hr)
          simp [hr, ha0]
      right_inv := fun ⟨S, g⟩ ↦ by
        have hsupp :
            supportOf ⟨fun r ↦ if hr : r ∈ S.1 then (g ⟨r, hr⟩).1 else 0, by
              rw [mem_nonZeroZeroDivisors_pi_iff]
              obtain ⟨q, hq⟩ := S.2.1
              have hex : ∃ r : Fin n, r ∉ S.1 := by
                by_contra hno
                push Not at hno
                exact S.2.2 (Finset.eq_univ_iff_forall.mpr hno)
              obtain ⟨r₀, hr₀⟩ := hex
              exact ⟨⟨q, by simp [hq, (g ⟨q, hq⟩).2]⟩, ⟨r₀, by simp [hr₀]⟩⟩⟩ = S := by
          apply Subtype.ext
          ext r
          rw [mem_supportOf_iff]
          by_cases hr : r ∈ S.1
          · simp [hr, (g ⟨r, hr⟩).2]
          · simp [hr]
        refine Sigma.ext hsupp ?_
        exact sigma_fun_heq (congrArg Subtype.val hsupp) _ _ fun r _ hrS ↦
          Subtype.ext (dite_eq_left hrS) }
  let e₂ : (Σ S : supportSet n, (S.1 → {c : F // c ≠ 0})) ≃
      Σ S : supportSet n, Fin ((Fintype.card F - 1) ^ S.1.card) :=
    Equiv.sigmaCongrRight fun S ↦ Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl (fun c : F ↦ c = 0),
        Fintype.card_subtype_eq])
  e₁.trans e₂

private lemma supportOf_zeroDivisorSigmaEquiv_symm {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) (S : supportSet n)
    (k : Fin ((Fintype.card F - 1) ^ S.1.card)) :
    supportOf ((zeroDivisorSigmaEquiv (F := F) n).symm ⟨S, k⟩) = S := by
  let x := (zeroDivisorSigmaEquiv (F := F) n).symm ⟨S, k⟩
  have hx : zeroDivisorSigmaEquiv (F := F) n x = ⟨S, k⟩ :=
    (zeroDivisorSigmaEquiv (F := F) n).apply_symm_apply ⟨S, k⟩
  exact congrArg Sigma.fst hx

/-- The $(2^n - 2) \times (2^n - 2)$ support-subset quotient matrix $M$ over $\mathbb{R}$ with
$(S, T)$-entry $(\alpha - 1)^{|T|}$ if $S \cap T = \emptyset$ and $0$ otherwise. -/
def subsetQuotientReal (α : ℝ) (n : ℕ) : Matrix (supportSet n) (supportSet n) ℝ :=
  Matrix.of fun S T ↦ if Disjoint S.1 T.1 then (α - 1) ^ T.1.card else 0

/-- The support-subset quotient matrix $M[m, n]$ over $\mathbb{R}$ for integer parameter $m$. -/
def subsetQuotient (m n : ℕ) : Matrix (supportSet n) (supportSet n) ℝ :=
  Matrix.of fun S T ↦ if Disjoint S.1 T.1 then (((m - 1 : ℕ) : ℝ) ^ T.1.card) else 0

theorem subsetQuotientReal_def (α : ℝ) (n : ℕ) :
    subsetQuotientReal α n =
      Matrix.of fun S T ↦ if Disjoint S.1 T.1 then (α - 1) ^ T.1.card else 0 := rfl

@[simp, grind =]
theorem subsetQuotientReal_apply (α : ℝ) (n : ℕ) (S T : supportSet n) :
    subsetQuotientReal α n S T = if Disjoint S.1 T.1 then (α - 1) ^ T.1.card else 0 := rfl

theorem subsetQuotient_def (m n : ℕ) :
    subsetQuotient m n =
      Matrix.of fun S T ↦ if Disjoint S.1 T.1 then (((m - 1 : ℕ) : ℝ) ^ T.1.card) else 0 := rfl

theorem subsetQuotient_eq_subsetQuotientReal {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    subsetQuotient m n = subsetQuotientReal (m : ℝ) n := by
  ext S T
  simp only [subsetQuotient_def, subsetQuotientReal_apply, Matrix.of_apply]
  split_ifs with h
  · push_cast [Nat.cast_sub hm]
    rfl
  · rfl

/-- Characteristic polynomial factorization of $\Gamma(\mathbb{F}_m^n)$ via the support-subset
blow-up quotient `subsetQuotient`. -/
theorem charpoly_zeroDivisorGraph_eq_charpoly_subsetQuotient_mul {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly =
      (subsetQuotient (Fintype.card F) n).charpoly *
        Polynomial.X ^ (Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2)) := by
  let e := zeroDivisorSigmaEquiv (F := F) n
  let p : supportSet n → ℕ := fun S ↦ (Fintype.card F - 1) ^ S.1.card
  let b : Matrix (supportSet n) (supportSet n) ℝ :=
    Matrix.of fun S T ↦ if Disjoint S.1 T.1 then 1 else 0
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hp : ∀ S : supportSet n, 1 ≤ p S := fun S ↦ Nat.one_le_pow _ _ (by omega)
  have hre :
      Matrix.reindex e e ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ) =
        Matrix.blockEquitableMatrix p 0 b := by
    ext ⟨S, a⟩ ⟨T, a'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Matrix.blockEquitableMatrix_apply, Pi.zero_apply, b, Matrix.of_apply]
    have hdisj_iff :
        (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj (e.symm ⟨S, a⟩) (e.symm ⟨T, a'⟩) ↔
          Disjoint S.1 T.1 := by
      rw [zeroDivisorGraph_adj_iff_disjoint_support, supportOf_zeroDivisorSigmaEquiv_symm,
        supportOf_zeroDivisorSigmaEquiv_symm]
    by_cases hST : S = T
    · subst hST
      have hnd : ¬ Disjoint S.1 S.1 := by
        rw [Finset.disjoint_self_iff_empty]
        exact S.2.1.ne_empty
      by_cases haa : a = a'
      · subst haa
        simp only [↓reduceIte, SimpleGraph.irrefl]
      · have huv : (⟨S, a⟩ : Σ S : supportSet n, Fin (p S)) ≠ ⟨S, a'⟩ := fun h ↦ by
          have := eq_of_heq (Sigma.ext_iff.mp h).2
          exact haa this
        simp only [huv, hdisj_iff, hnd, ↓reduceIte]
    · have huv : (⟨S, a⟩ : Σ S : supportSet n, Fin (p S)) ≠ ⟨T, a'⟩ :=
        fun h ↦ hST (Sigma.ext_iff.mp h).1
      simp only [huv, hST, hdisj_iff, ↓reduceIte]
  have hq :
      Matrix.blockEquitableQuotient p 0 b = subsetQuotient (Fintype.card F) n := by
    ext S T
    simp only [Matrix.blockEquitableQuotient_apply, b, Matrix.of_apply, subsetQuotient_def, p]
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte, Finset.disjoint_self_iff_empty, S.2.1.ne_empty, Pi.zero_apply,
        mul_zero]
    · simp only [hST, ↓reduceIte]
      split_ifs <;> simp [Nat.cast_pow]
  have hchar := Matrix.charpoly_blockEquitableMatrix p hp 0 b
  rw [← hre, Matrix.charpoly_reindex, hq] at hchar
  have hsum_exp :
      ∑ S : supportSet n, (p S - 1) =
        Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2) := by
    have hcard_sigma :
        ∑ S : supportSet n, p S = Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 := by
      have h1 : ∑ S : supportSet n, p S = ∑ S : supportSet n, Fintype.card (Fin (p S)) := by
        simp
      rw [h1, ← Fintype.card_sigma, ← Fintype.card_congr e]
      exact card_nonZeroZeroDivisors_pi hn
    have hle : ∑ S : supportSet n, 1 ≤ ∑ S : supportSet n, p S :=
      Finset.sum_le_sum fun S _ ↦ hp S
    have hsub :
        ∑ S : supportSet n, (p S - 1) = (∑ S : supportSet n, p S) - ∑ _S : supportSet n, 1 :=
      Nat.eq_sub_of_add_eq (by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ ↦ Nat.sub_add_cancel (hp S))
    rw [hsub, hcard_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      card_supportSet hn]
  have hprod_X :
      ∏ S : supportSet n, (Polynomial.X + Polynomial.C ((0 : supportSet n → ℝ) S)) ^ (p S - 1) =
        Polynomial.X ^ (Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2)) := by
    simp only [Pi.zero_apply, map_zero, add_zero, Finset.prod_pow_eq_pow_sum, hsum_exp]
  rw [hchar, hprod_X]

/-- For $m = 2$, the zero-exponent factor in
`charpoly_zeroDivisorGraph_eq_charpoly_subsetQuotient_mul` is $0$. -/
theorem card_sub_two_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n - (2 - 1) ^ n - 1 - (2 ^ n - 2) = 0 := by
  simp only [Nat.reduceSub, one_pow]
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- For $m \ge 3$ and $n \ge 2$, the zero-exponent factor is strictly positive. -/
theorem card_sub_pos_of_three_le {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    0 < m ^ n - (m - 1) ^ n - 1 - (2 ^ n - 2) := by
  have hpow_le : ∀ k : ℕ, 2 ≤ k → (m - 1) ^ k + 2 ^ k + 1 ≤ m ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      zify [show 1 ≤ m by omega]
      nlinarith
    | succ k hk ih =>
      have h2 : 2 ≤ m - 1 := by omega
      calc
        (m - 1) ^ (k + 1) + 2 ^ (k + 1) + 1
            = (m - 1) * (m - 1) ^ k + 2 * 2 ^ k + 1 := by ring
        _ ≤ (m - 1) * (m - 1) ^ k + (m - 1) * 2 ^ k + (m - 1) * 1 :=
            Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _) (by omega)
        _ = (m - 1) * ((m - 1) ^ k + 2 ^ k + 1) := by ring
        _ ≤ (m - 1) * m ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ m * m ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = m ^ (k + 1) := (pow_succ' m k).symm
  have hstep := hpow_le n hn
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end SupportBlowUp

/-! ### 3. Full Subset Operator and Tensor-Product Eigenbasis -/

section FullSubsetEigenbasis

/-- The extended $2^n \times 2^n$ operator $\widetilde{M}$ on all subsets `Finset (Fin n)`. -/
def fullSubsetOp (α : ℝ) (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun S T ↦ if Disjoint S T then (α - 1) ^ T.card else 0

theorem fullSubsetOp_def (α : ℝ) (n : ℕ) :
    fullSubsetOp α n = Matrix.of fun S T ↦ if Disjoint S T then (α - 1) ^ T.card else 0 := rfl

@[simp, grind =]
theorem fullSubsetOp_apply (α : ℝ) (n : ℕ) (S T : Finset (Fin n)) :
    fullSubsetOp α n S T = if Disjoint S T then (α - 1) ^ T.card else 0 := rfl

/-- Tensor-product vector on `Finset (Fin n)` associated with `n` 2-vectors `u : Fin n → Fin 2 → ℝ`.
-/
def prodVec {n : ℕ} (u : Fin n → (Fin 2 → ℝ)) (S : Finset (Fin n)) : ℝ :=
  ∏ r : Fin n, u r (if r ∈ S then 1 else 0)

theorem prodVec_def {n : ℕ} (u : Fin n → (Fin 2 → ℝ)) :
    prodVec u = fun S : Finset (Fin n) ↦ ∏ r : Fin n, u r (if r ∈ S then 1 else 0) := rfl

@[simp, grind =]
theorem prodVec_apply {n : ℕ} (u : Fin n → (Fin 2 → ℝ)) (S : Finset (Fin n)) :
    prodVec u S = ∏ r : Fin n, u r (if r ∈ S then 1 else 0) := rfl

private def finsetEquivFin2Fun (n : ℕ) : Finset (Fin n) ≃ (Fin n → Fin 2) where
  toFun T r := if r ∈ T then 1 else 0
  invFun f := Finset.univ.filter fun r : Fin n ↦ f r = 1
  left_inv T := by ext r; simp
  right_inv f := by
    ext r
    have hrlt := (f r).isLt
    by_cases hr : f r = 1
    · simp [hr]
    · have h0 : f r = 0 := Fin.ext (show (f r).1 = 0 by omega)
      simp [h0]

private lemma finsetEquivFin2Fun_apply (n : ℕ) (T : Finset (Fin n)) (r : Fin n) :
    finsetEquivFin2Fun n T r = if r ∈ T then 1 else 0 := rfl

/-- Kronecker action of `fullSubsetOp` on a product vector `prodVec u` factors through
`genFibMatrix α`. -/
theorem fullSubsetOp_mulVec_prodVec (α : ℝ) (n : ℕ) (u : Fin n → (Fin 2 → ℝ)) :
    fullSubsetOp α n *ᵥ prodVec u = prodVec (fun r ↦ genFibMatrix α *ᵥ u r) := by
  ext S
  simp only [Matrix.mulVec, dotProduct, fullSubsetOp_apply, prodVec_apply]
  have hterm : ∀ T : Finset (Fin n),
      (if Disjoint S T then (α - 1) ^ T.card else 0) * (∏ r : Fin n, u r (if r ∈ T then 1 else 0)) =
        ∏ r : Fin n,
          genFibMatrix α (if r ∈ S then 1 else 0) (if r ∈ T then 1 else 0) *
            u r (if r ∈ T then 1 else 0) := by
    intro T
    rw [Finset.prod_mul_distrib]
    by_cases hdisj : Disjoint S T
    · simp only [hdisj, ↓reduceIte, mul_eq_mul_right_iff]
      left
      have hfactor :
          ∏ r : Fin n, genFibMatrix α (if r ∈ S then 1 else 0) (if r ∈ T then 1 else 0) =
            ∏ r : Fin n, (if r ∈ T then α - 1 else 1) := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hrS : r ∈ S <;> by_cases hrT : r ∈ T
        · exact absurd hrT (Finset.disjoint_left.mp hdisj hrS)
        · simp [hrS, hrT]
        · simp [hrS, hrT]
        · simp [hrS, hrT]
      have hfilt : (Finset.univ.filter fun r : Fin n ↦ r ∈ T) = T := by
        ext r; simp
      rw [hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt, Finset.prod_const]
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨r₀, hr₀S, hr₀T⟩ := hdisj
      have hzero : ∏ r : Fin n, genFibMatrix α (if r ∈ S then 1 else 0) (if r ∈ T then 1 else 0) =
          0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        simp [hr₀S, hr₀T]
      simp [Finset.not_disjoint_iff.mpr ⟨r₀, hr₀S, hr₀T⟩, hzero]
  simp_rw [hterm]
  have hsum_eq :
      (∑ T : Finset (Fin n),
          ∏ r : Fin n,
            genFibMatrix α (if r ∈ S then 1 else 0) (if r ∈ T then 1 else 0) *
              u r (if r ∈ T then 1 else 0)) =
        ∑ f : Fin n → Fin 2,
          ∏ r : Fin n, genFibMatrix α (if r ∈ S then 1 else 0) (f r) * u r (f r) :=
    Fintype.sum_equiv (finsetEquivFin2Fun n) _ _ fun T ↦ by
      simp [finsetEquivFin2Fun_apply]
  rw [hsum_eq, ← Fintype.prod_sum fun r x ↦ genFibMatrix α (if r ∈ S then 1 else 0) x * u r x]

/-- Inner product of two tensor-product vectors `prodVec v` and `prodVec w` factors over
coordinates. -/
theorem dotProduct_prodVec {n : ℕ} (v w : Fin n → (Fin 2 → ℝ)) :
    prodVec v ⬝ᵥ prodVec w = ∏ r : Fin n, (v r ⬝ᵥ w r) := by
  simp only [dotProduct, prodVec_apply]
  have hmul : ∀ T : Finset (Fin n),
      (∏ r : Fin n, v r (if r ∈ T then 1 else 0)) * (∏ r : Fin n, w r (if r ∈ T then 1 else 0)) =
        ∏ r : Fin n, v r (if r ∈ T then 1 else 0) * w r (if r ∈ T then 1 else 0) :=
    fun T ↦ (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  have hsum_eq :
      (∑ T : Finset (Fin n),
          ∏ r : Fin n, v r (if r ∈ T then 1 else 0) * w r (if r ∈ T then 1 else 0)) =
        ∑ f : Fin n → Fin 2, ∏ r : Fin n, v r (f r) * w r (f r) :=
    Fintype.sum_equiv (finsetEquivFin2Fun n) _ _ fun T ↦ by
      simp [finsetEquivFin2Fun_apply]
  rw [hsum_eq, ← Fintype.prod_sum fun r x ↦ v r x * w r x]

/-- The eigenvector `uPlus α = ![1, φ⁻¹]` of `genFibMatrix α` with eigenvalue `φ`. -/
noncomputable def uPlus (α : ℝ) : Fin 2 → ℝ :=
  ![1, (genGoldenRatio α)⁻¹]

theorem uPlus_def (α : ℝ) : uPlus α = ![1, (genGoldenRatio α)⁻¹] := rfl

@[simp]
theorem uPlus_zero (α : ℝ) : uPlus α 0 = 1 := rfl

@[simp]
theorem uPlus_one (α : ℝ) : uPlus α 1 = (genGoldenRatio α)⁻¹ := rfl

/-- The eigenvector `uMinus α = ![1, ξ⁻¹]` of `genFibMatrix α` with eigenvalue `ξ`. -/
noncomputable def uMinus (α : ℝ) : Fin 2 → ℝ :=
  ![1, (genGoldenConj α)⁻¹]

theorem uMinus_def (α : ℝ) : uMinus α = ![1, (genGoldenConj α)⁻¹] := rfl

@[simp]
theorem uMinus_zero (α : ℝ) : uMinus α 0 = 1 := rfl

@[simp]
theorem uMinus_one (α : ℝ) : uMinus α 1 = (genGoldenConj α)⁻¹ := rfl

theorem genFibMatrix_mulVec_uPlus {α : ℝ} (hα : 1 < α) :
    genFibMatrix α *ᵥ uPlus α = genGoldenRatio α • uPlus α := by
  have hphi := genGoldenRatio_ne_zero hα
  have hsq := genGoldenRatio_sq hα.le
  ext i
  fin_cases i <;> simp [uPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · field_simp [hphi]
    linarith
  · field_simp [hphi]

theorem genFibMatrix_mulVec_uMinus {α : ℝ} (hα : 1 < α) :
    genFibMatrix α *ᵥ uMinus α = genGoldenConj α • uMinus α := by
  have hxi := genGoldenConj_ne_zero hα
  have hsq := genGoldenConj_sq hα.le
  ext i
  fin_cases i <;> simp [uMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · field_simp [hxi]
    linarith
  · field_simp [hxi]

/-- The subset eigenbasis vector $w_A = \bigotimes_{r} u_{r \in A}$
for $A \subseteq \mathrm{Fin}\,n$. -/
noncomputable def eigenProdVec (α : ℝ) {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  prodVec fun r ↦ if r ∈ A then uPlus α else uMinus α

theorem eigenProdVec_def (α : ℝ) {n : ℕ} (A : Finset (Fin n)) :
    eigenProdVec α A = prodVec fun r ↦ if r ∈ A then uPlus α else uMinus α := rfl

@[simp]
theorem eigenProdVec_empty (α : ℝ) {n : ℕ} (A : Finset (Fin n)) :
    eigenProdVec α A ∅ = 1 := by
  rw [eigenProdVec_def, prodVec_apply]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  by_cases hr : r ∈ A <;> simp [hr, uPlus, uMinus]

@[simp]
theorem eigenProdVec_univ (α : ℝ) {n : ℕ} (A : Finset (Fin n)) :
    eigenProdVec α A Finset.univ =
      (genGoldenRatio α)⁻¹ ^ A.card * (genGoldenConj α)⁻¹ ^ (n - A.card) := by
  rw [eigenProdVec_def, prodVec_apply]
  have hfac : ∀ r : Fin n,
      (if r ∈ A then uPlus α else uMinus α)
          (if r ∈ (Finset.univ : Finset (Fin n)) then 1 else 0) =
        if r ∈ A then (genGoldenRatio α)⁻¹ else (genGoldenConj α)⁻¹ := fun r ↦ by
    by_cases hr : r ∈ A <;> simp [hr, uPlus, uMinus]
  have hcomp : (Finset.univ.filter fun r : Fin n ↦ r ∉ A) = Aᶜ := by
    ext r; simp
  simp_rw [hfac, Finset.prod_ite]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hcomp, Finset.prod_const, Finset.prod_const,
    Finset.card_compl, Fintype.card_fin]

/-- `eigenProdVec α A` is an eigenvector of `fullSubsetOp α n` with eigenvalue
`genGoldenPow α n A.card`. -/
theorem fullSubsetOp_mulVec_eigenProdVec {α : ℝ} (hα : 1 < α) {n : ℕ} (A : Finset (Fin n)) :
    fullSubsetOp α n *ᵥ eigenProdVec α A = genGoldenPow α n A.card • eigenProdVec α A := by
  rw [eigenProdVec_def, fullSubsetOp_mulVec_prodVec]
  have hcoord : (fun r : Fin n ↦ genFibMatrix α *ᵥ (if r ∈ A then uPlus α else uMinus α)) =
      fun r : Fin n ↦
        (if r ∈ A then genGoldenRatio α else genGoldenConj α) •
          (if r ∈ A then uPlus α else uMinus α) := by
    ext r i
    by_cases hr : r ∈ A
    · simp [hr, genFibMatrix_mulVec_uPlus hα]
    · simp [hr, genFibMatrix_mulVec_uMinus hα]
  rw [hcoord]
  ext S
  simp only [prodVec_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  have hcomp : (Finset.univ.filter fun r : Fin n ↦ r ∉ A) = Aᶜ := by
    ext r; simp
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, hcomp, Finset.prod_const,
    Finset.prod_const, Finset.card_compl, Fintype.card_fin, genGoldenPow_def]

private noncomputable def uPlusDual (α : ℝ) : Fin 2 → ℝ :=
  ![(genGoldenConj α)⁻¹, -1]

private noncomputable def uMinusDual (α : ℝ) : Fin 2 → ℝ :=
  ![(genGoldenRatio α)⁻¹, -1]

private lemma uPlusDual_dot_uMinus (α : ℝ) : uPlusDual α ⬝ᵥ uMinus α = 0 := by
  simp [uPlusDual, uMinus, dotProduct, Fin.sum_univ_two]

private lemma uMinusDual_dot_uPlus (α : ℝ) : uMinusDual α ⬝ᵥ uPlus α = 0 := by
  simp [uMinusDual, uPlus, dotProduct, Fin.sum_univ_two]

private lemma uPlusDual_dot_uPlus {α : ℝ} (hα : 1 < α) : uPlusDual α ⬝ᵥ uPlus α ≠ 0 := by
  simp only [uPlusDual, uPlus, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, neg_mul, one_mul]
  intro h
  have hne : genGoldenRatio α ≠ genGoldenConj α := by
    have := genGoldenRatio_gt_one hα
    have := genGoldenConj_neg hα
    linarith
  exact hne (inv_injective (sub_eq_zero.mp (by linarith)).symm)

private lemma uMinusDual_dot_uMinus {α : ℝ} (hα : 1 < α) : uMinusDual α ⬝ᵥ uMinus α ≠ 0 := by
  simp only [uMinusDual, uMinus, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, neg_mul, one_mul]
  intro h
  have hne : genGoldenRatio α ≠ genGoldenConj α := by
    have := genGoldenRatio_gt_one hα
    have := genGoldenConj_neg hα
    linarith
  exact hne (inv_injective (sub_eq_zero.mp (by linarith)))

/-- For $\alpha > 1$, the $2^n$ eigenvectors `{eigenProdVec α A | A : Finset (Fin n)}` are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_eigenProdVec {α : ℝ} (hα : 1 < α) (n : ℕ) :
    LinearIndependent ℝ (eigenProdVec α (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum B
  let dualB : Finset (Fin n) → ℝ :=
    prodVec fun r ↦ if r ∈ B then uPlusDual α else uMinusDual α
  have hdot : dualB ⬝ᵥ (∑ A : Finset (Fin n), c A • eigenProdVec α A) = 0 := by
    rw [hsum, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  have hterm : ∀ A : Finset (Fin n),
      dualB ⬝ᵥ (c A • eigenProdVec α A) =
        if A = B then c B * ∏ r : Fin n,
          ((if r ∈ B then uPlusDual α else uMinusDual α) ⬝ᵥ
            (if r ∈ B then uPlus α else uMinus α)) else 0 := fun A ↦ by
    rw [dotProduct_smul, smul_eq_mul, eigenProdVec_def, dotProduct_prodVec]
    by_cases hAB : A = B
    · subst hAB
      simp
    · suffices h0 :
          ∏ r : Fin n,
            ((if r ∈ B then uPlusDual α else uMinusDual α) ⬝ᵥ
              (if r ∈ A then uPlus α else uMinus α)) = 0 by
        simp only [hAB, ↓reduceIte, h0, mul_zero]
      have hdiff : ∃ r₀ : Fin n, (r₀ ∈ B ∧ r₀ ∉ A) ∨ (r₀ ∈ A ∧ r₀ ∉ B) := by
        by_contra hno
        push Not at hno
        apply hAB
        ext r
        exact ⟨fun hrA ↦ (hno r).2 hrA, fun hrB ↦ (hno r).1 hrB⟩
      rcases hdiff with ⟨r₀, ⟨hrB, hrA⟩ | ⟨hrA, hrB⟩⟩
      · refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        simp only [hrB, hrA, ↓reduceIte, uPlusDual_dot_uMinus]
      · refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        simp only [hrB, hrA, ↓reduceIte, uMinusDual_dot_uPlus]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_eq_zero] at hdot
  refine hdot.resolve_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
  by_cases hr : r ∈ B
  · simp only [hr, ↓reduceIte]
    exact uPlusDual_dot_uPlus hα
  · simp only [hr, ↓reduceIte]
    exact uMinusDual_dot_uMinus hα

end FullSubsetEigenbasis

end Papers.arxiv_2604_26603
