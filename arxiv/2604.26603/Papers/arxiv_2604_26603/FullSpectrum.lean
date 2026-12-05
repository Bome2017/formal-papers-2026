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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2604_26603.QuotientSpectra

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Multiset.Dedup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Complete Adjacency Spectrum of Zero-Divisor Graphs of $\mathbb{F}_m^n$

This module establishes spectral disjointness of $P[\alpha, n]$ and $-Q[\alpha, n]$, simplicity of
the eigenvalues of $P[m, n]$ and $-Q[m, n]$, and the complete adjacency spectrum and algebraic
multiplicities of the zero-divisor graph $\Gamma(\mathbb{F}_m^n)$ across both the $m \ge 3$ regime
and the Boolean $m = 2$ regime.

## Main declarations

- `not_isRoot_charpoly_quotientPReal_genGoldenPow`, `not_isRoot_charpoly_quotientP_genGoldenPow`,
  and `disjoint_roots_quotientP_neg_quotientQ`: for $\alpha > 1$ (and integers $m \ge 2$) and
  $n \ge 2$, none of the eigenvalues $\phi^i \xi^{n - i}$ ($1 \le i \le n - 1$) of $-Q[\alpha, n]$
  is an eigenvalue of $P[\alpha, n]$.
- `rootMultiplicity_charpoly_quotientP_eq_one`, `rootMultiplicity_charpoly_neg_quotientQ_eq_one`,
  and `rootMultiplicity_charpoly_quotientQ_eq_one`: all eigenvalues of $P[m, n]$, $-Q[m, n]$, and
  $Q[m, n]$ over a finite field $\mathbb{F}_m$ ($m \ge 2$) are simple and nonzero.
- `charpoly_zeroDivisorGraph_eq`: exact characteristic polynomial factorization of
  $\Gamma(\mathbb{F}_m^n)$ for all finite fields $\mathbb{F}_m$ ($m \ge 2$) and $n \ge 2$.
- `spectrum_zeroDivisorGraph_of_three_le`: for $m \ge 3$ and $n \ge 2$, the eigenvalues of
  $\Gamma(\mathbb{F}_m^n)$ consist precisely of the eigenvalues of $P[m, n]$ (each simple), the
  eigenvalues $\phi^i \xi^{n - i}$ of $-Q[m, n]$ with multiplicity $\binom{n}{i} - 1 \ge 1$ for
  $1 \le i \le n - 1$, and $0$ with multiplicity $m^n - (m - 1)^n - 1 - (2^n - 2) > 0$.
- `spectrum_zeroDivisorGraph_card_two` and `not_isRoot_zero_charpoly_zeroDivisorGraph_zmod2_fin2`:
  for the Boolean case $m = 2$ ($n \ge 2$), the eigenvalues of $\Gamma(\mathbb{F}_2^n)$ consist
  solely of the eigenvalues of $P[2, n]$ (each simple) and $\phi^i \xi^{n - i}$ with multiplicity
  $\binom{n}{i} - 1 \ge 1$ ($0$ is never an eigenvalue, witnessed concretely on `Fin 2 → ZMod 2`).

## Source correspondence

Corresponds to Section 1 (`\label{spectS}` at L141–144 and Boolean note at L144) of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`).

## Formalization Notes

- In `\label{spectS}` (L141–143 of `arXiv:2604.26603v2`), the display hypothesis writes $m \ge 2$
  while asserting that $0$ occurs in the spectrum of $\Gamma(R_n)$; as noted immediately below at
  L144, for the Boolean ring ($m = 2$) $0$ does not occur as an eigenvalue. Both regimes ($m \ge 3$
  and $m = 2$) and the concrete counterexample `Fin 2 → ZMod 2` are formalized explicitly here; see
  `README.md#formalization-notes`.

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_26603

/-! ### 1. Disjointness of Spectra of $P[\alpha, n]$ and $-Q[\alpha, n]$ -/

section DisjointQuotientSpectra

private noncomputable def uPlusDualFull (α : ℝ) : Fin 2 → ℝ :=
  ![(genGoldenConj α)⁻¹, -1]

private noncomputable def uMinusDualFull (α : ℝ) : Fin 2 → ℝ :=
  ![(genGoldenRatio α)⁻¹, -1]

private lemma uPlusDualFull_dot_uMinus (α : ℝ) : uPlusDualFull α ⬝ᵥ uMinus α = 0 := by
  simp [uPlusDualFull, dotProduct, Fin.sum_univ_two]

private lemma uMinusDualFull_dot_uPlus (α : ℝ) : uMinusDualFull α ⬝ᵥ uPlus α = 0 := by
  simp [uMinusDualFull, dotProduct, Fin.sum_univ_two]

private lemma uPlusDualFull_dot_uPlus {α : ℝ} (hα : 1 < α) : uPlusDualFull α ⬝ᵥ uPlus α ≠ 0 := by
  simp only [uPlusDualFull, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, uPlus_zero, uPlus_one, mul_one, neg_mul, one_mul]
  intro h
  have hgt := genGoldenRatio_gt_one hα
  have hlt := genGoldenConj_neg hα
  have hinv_eq : (genGoldenConj α)⁻¹ = (genGoldenRatio α)⁻¹ := by linarith
  have heq := inv_injective hinv_eq
  linarith

private lemma uMinusDualFull_dot_uMinus {α : ℝ} (hα : 1 < α) :
    uMinusDualFull α ⬝ᵥ uMinus α ≠ 0 := by
  simp only [uMinusDualFull, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, uMinus_zero, uMinus_one, mul_one, neg_mul,
    one_mul]
  intro h
  have hgt := genGoldenRatio_gt_one hα
  have hlt := genGoldenConj_neg hα
  have hinv_eq : (genGoldenRatio α)⁻¹ = (genGoldenConj α)⁻¹ := by linarith
  have heq := inv_injective hinv_eq
  linarith

private noncomputable def dualOf (α : ℝ) {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  prodVec fun r ↦ if r ∈ A then uPlusDualFull α else uMinusDualFull α

private lemma dualProd_map_perm (α : ℝ) {n : ℕ} {A A₀ : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ r : Fin n, σ r ∈ A ↔ r ∈ A₀) (S : Finset (Fin n)) :
    dualOf α A (S.image σ) = dualOf α A₀ S := by
  simp only [dualOf, prodVec_apply]
  let φ : Fin n → ℝ := fun x ↦
    (if x ∈ A then uPlusDualFull α else uMinusDualFull α) (if x ∈ S.image σ then 1 else 0)
  have hcomp : (∏ r : Fin n, φ (σ r)) = ∏ x : Fin n, φ x :=
    Fintype.prod_equiv σ (fun r ↦ φ (σ r)) φ (fun _ ↦ rfl)
  rw [← hcomp]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  dsimp only [φ]
  have hmemA : σ r ∈ A ↔ r ∈ A₀ := hσ r
  have hmemS : σ r ∈ S.image σ ↔ r ∈ S := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨s, hs, hss⟩ ↦ σ.injective hss ▸ hs, fun hr ↦ ⟨r, hr, rfl⟩⟩
  simp only [hmemA, hmemS]

private lemma dualOf_dot_eigenProdVec (α : ℝ) {n : ℕ} (A B : Finset (Fin n)) :
    dualOf α B ⬝ᵥ eigenProdVec α A =
      if A = B then
        ∏ r : Fin n,
          ((if r ∈ B then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
            (if r ∈ B then uPlus α else uMinus α))
      else 0 := by
  rw [dualOf, eigenProdVec_def, dotProduct_prodVec]
  by_cases hAB : A = B
  · subst hAB
    simp
  · suffices h0 :
        ∏ r : Fin n,
          ((if r ∈ B then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
            (if r ∈ A then uPlus α else uMinus α)) = 0 by
      simp only [hAB, ↓reduceIte, h0]
    have hdiff : ∃ r₀ : Fin n, (r₀ ∈ B ∧ r₀ ∉ A) ∨ (r₀ ∈ A ∧ r₀ ∉ B) := by
      by_contra hno
      push Not at hno
      apply hAB
      ext r
      exact ⟨fun hrA ↦ (hno r).2 hrA, fun hrB ↦ (hno r).1 hrB⟩
    rcases hdiff with ⟨r₀, ⟨hrB, hrA⟩ | ⟨hrA, hrB⟩⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      simp only [hrB, hrA, ↓reduceIte, uPlusDualFull_dot_uMinus]
    · refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      simp only [hrB, hrA, ↓reduceIte, uMinusDualFull_dot_uPlus]

private lemma dualOf_dot_self_ne_zero {α : ℝ} (hα : 1 < α) {n : ℕ} (B : Finset (Fin n)) :
    (∏ r : Fin n,
      ((if r ∈ B then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
        (if r ∈ B then uPlus α else uMinus α))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
  by_cases hr : r ∈ B
  · simp only [hr, ↓reduceIte]
    exact uPlusDualFull_dot_uPlus hα
  · simp only [hr, ↓reduceIte]
    exact uMinusDualFull_dot_uMinus hα

/-- For $\alpha > 1$, $n \ge 2$, and $1 \le i \le n - 1$, the eigenvalue $\phi^i \xi^{n - i}$ of
$-Q[\alpha, n]$ is never a root of $(P[\alpha, n]).\mathrm{charpoly}$. -/
theorem not_isRoot_charpoly_quotientPReal_genGoldenPow {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (n - 1)) :
    ¬ (quotientPReal α n).charpoly.IsRoot (genGoldenPow α n i) := by
  have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi_le : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
  let lam := genGoldenPow α n i
  intro hroot
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hroot
  obtain ⟨y, hy_ne, hy0⟩ := hroot
  have hy_eig : quotientPReal α n *ᵥ y = lam • y := by
    ext k
    have hk := congrFun hy0 k
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
      Pi.zero_apply, sub_eq_zero] at hk
    simpa [Pi.smul_apply, smul_eq_mul] using hk.symm
  let x : supportSet n → ℝ := fun S ↦ y (supportCardBin S)
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hy_ne
    ext k
    obtain ⟨S, hS⟩ := surjective_supportCardBin hn k
    have hval := congrFun hx0 S
    dsimp only [x] at hval
    rwa [hS] at hval
  have hx_eig : subsetQuotientReal α n *ᵥ x = lam • x := by
    ext S
    dsimp only [x]
    rw [subsetQuotientReal_mulVec_card, hy_eig]
    rfl
  let xtilde : Finset (Fin n) → ℝ := fun S ↦
    if h : S.Nonempty ∧ S ≠ Finset.univ then x ⟨S, h⟩ else 0
  have hxtilde_empty : xtilde ∅ = 0 := by
    have hnot : ¬ ((∅ : Finset (Fin n)).Nonempty ∧ (∅ : Finset (Fin n)) ≠ Finset.univ) :=
      fun h ↦ Finset.not_nonempty_empty h.1
    dsimp only [xtilde]
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hxtilde_univ : xtilde Finset.univ = 0 := by
    have hnot : ¬ ((Finset.univ : Finset (Fin n)).Nonempty ∧
        (Finset.univ : Finset (Fin n)) ≠ Finset.univ) := fun h ↦ h.2 rfl
    dsimp only [xtilde]
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hxtilde_supp : ∀ S : supportSet n, xtilde S.1 = x S := fun S ↦ by
    dsimp only [xtilde]
    exact dite_eq_left_of_eq_true (eq_true S.2)
  have hxtilde_perm : ∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)),
      xtilde (S.image σ) = xtilde S := fun σ S ↦ by
    by_cases hSe : S = ∅
    · subst hSe
      rw [Finset.image_empty]
    · by_cases hSu : S = Finset.univ
      · subst hSu
        have himg_u : (Finset.univ : Finset (Fin n)).image σ = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ]
        rw [himg_u]
      · have hS : S.Nonempty ∧ S ≠ Finset.univ := ⟨Finset.nonempty_iff_ne_empty.mpr hSe, hSu⟩
        have hSimg : (S.image σ).Nonempty ∧ S.image σ ≠ Finset.univ := by
          refine ⟨hS.1.image σ, fun hu ↦ hSu ?_⟩
          have hc := congrArg Finset.card hu
          rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ] at hc
          exact Finset.eq_univ_of_card _ hc
        rw [hxtilde_supp ⟨S.image σ, hSimg⟩, hxtilde_supp ⟨S, hS⟩]
        dsimp only [x]
        congr 1
        ext
        change n - 1 - (S.image σ).card = n - 1 - S.card
        rw [Finset.card_image_of_injective _ σ.injective]
  let c₀ : ℝ := (fullSubsetOp α n *ᵥ xtilde) ∅
  have hxtilde_op : fullSubsetOp α n *ᵥ xtilde = lam • xtilde + Pi.single ∅ c₀ := by
    ext S
    by_cases hSe : S = ∅
    · subst hSe
      simp [c₀, hxtilde_empty]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hSe, add_zero]
      by_cases hSu : S = Finset.univ
      · subst hSu
        rw [Pi.smul_apply, smul_eq_mul, hxtilde_univ, mul_zero]
        simp only [Matrix.mulVec, dotProduct, fullSubsetOp_apply]
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        by_cases hTe : T = ∅
        · subst hTe
          rw [hxtilde_empty, mul_zero]
        · have hnd : ¬ Disjoint (Finset.univ : Finset (Fin n)) T := by
            obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
            exact fun hd ↦ Finset.disjoint_left.mp hd (Finset.mem_univ t) ht
          simp [hnd]
      · let S' : supportSet n := ⟨S, Finset.nonempty_iff_ne_empty.mpr hSe, hSu⟩
        have hres := subsetQuotientReal_mulVec_res α n xtilde hxtilde_empty S'
        have hfun : (fun T : supportSet n ↦ xtilde T.1) = x := funext hxtilde_supp
        rw [hfun, hx_eig, Pi.smul_apply, smul_eq_mul] at hres
        change (fullSubsetOp α n *ᵥ xtilde) S'.1 = lam * xtilde S'.1
        rw [← hres, hxtilde_supp S']
  have hspan_top : Submodule.span ℝ (Set.range (eigenProdVec α (n := n))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card (linearIndependent_eigenProdVec hα n), Module.finrank_pi]
  let b : Module.Basis (Finset (Fin n)) ℝ (Finset (Fin n) → ℝ) :=
    Module.Basis.mk (linearIndependent_eigenProdVec hα n) hspan_top.ge
  let a : Finset (Fin n) → ℝ := b.repr xtilde
  have hxtilde_sum : ∑ A : Finset (Fin n), a A • eigenProdVec α A = xtilde := by
    simpa [a, b] using b.sum_repr xtilde
  have ha_dot : ∀ B : Finset (Fin n),
      dualOf α B ⬝ᵥ xtilde =
        a B * ∏ r : Fin n,
          ((if r ∈ B then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
            (if r ∈ B then uPlus α else uMinus α)) := fun B ↦ by
    rw [← hxtilde_sum, dotProduct_sum]
    have hterm : ∀ A : Finset (Fin n),
        dualOf α B ⬝ᵥ (a A • eigenProdVec α A) =
          if A = B then
            a B * ∏ r : Fin n,
              ((if r ∈ B then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
                (if r ∈ B then uPlus α else uMinus α))
          else 0 := fun A ↦ by
      rw [dotProduct_smul, smul_eq_mul, dualOf_dot_eigenProdVec]
      by_cases hAB : A = B
      · subst hAB
        simp
      · simp [hAB]
    simp [hterm]
  let A₀ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < i
  have hA₀_card : A₀.card = i := by
    have hbij : A₀.card = (Finset.range i).card :=
      Finset.card_bij (fun r _ ↦ r.1)
        (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have ha_const : ∀ A : Finset (Fin n), A.card = i → a A = a A₀ := fun A hAc ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_mem_iff (hA₀_card.trans hAc.symm)
    have hdot_eq : dualOf α A ⬝ᵥ xtilde = dualOf α A₀ ⬝ᵥ xtilde := by
      simp only [dotProduct]
      symm
      refine Finset.sum_bij (fun S _ ↦ S.image σ) (fun _ _ ↦ Finset.mem_univ _)
        (fun S₁ _ S₂ _ h ↦ Finset.image_injective σ.injective h)
        (fun S _ ↦ ⟨S.image σ.symm, Finset.mem_univ _, by ext r; simp [Finset.mem_image]⟩)
        (fun S _ ↦ ?_)
      rw [dualProd_map_perm α σ hσ S, hxtilde_perm σ S]
    have hprod_eq :
        (∏ r : Fin n,
            ((if r ∈ A then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
              (if r ∈ A then uPlus α else uMinus α))) =
          ∏ r : Fin n,
            ((if r ∈ A₀ then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
              (if r ∈ A₀ then uPlus α else uMinus α)) := by
      let ψ : Fin n → ℝ := fun x ↦
        (if x ∈ A then uPlusDualFull α else uMinusDualFull α) ⬝ᵥ
          (if x ∈ A then uPlus α else uMinus α)
      have hcomp : (∏ r : Fin n, ψ (σ r)) = ∏ x : Fin n, ψ x :=
        Fintype.prod_equiv σ (fun r ↦ ψ (σ r)) ψ (fun _ ↦ rfl)
      rw [← hcomp]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [ψ]
      simp only [hσ r]
    rw [ha_dot A, ha_dot A₀, hprod_eq] at hdot_eq
    exact mul_right_cancel₀ (dualOf_dot_self_ne_zero hα A₀) hdot_eq
  have hop_sum :
      fullSubsetOp α n *ᵥ xtilde =
        ∑ A : Finset (Fin n), (a A * genGoldenPow α n A.card) • eigenProdVec α A := by
    rw [← hxtilde_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Matrix.mulVec_smul, fullSubsetOp_mulVec_eigenProdVec hα, smul_smul]
  have hop_diff :
      ∑ A : Finset (Fin n), (a A * (genGoldenPow α n A.card - lam)) • eigenProdVec α A =
        Pi.single ∅ c₀ := by
    have h1 :
        ∑ A : Finset (Fin n), (a A * (genGoldenPow α n A.card - lam)) • eigenProdVec α A =
          fullSubsetOp α n *ᵥ xtilde - lam • xtilde := by
      rw [hop_sum, ← hxtilde_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [smul_smul, mul_sub, sub_smul, mul_comm lam (a A)]
    rw [h1, hxtilde_op, add_sub_cancel_left]
  have hd_A₀ : dualOf α A₀ ⬝ᵥ Pi.single ∅ c₀ = 0 := by
    rw [← hop_diff, dotProduct_sum]
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dualOf_dot_eigenProdVec]
    by_cases hBA : B = A₀
    · subst hBA
      simp [hA₀_card, lam]
    · simp [hBA]
  have hd_single : dualOf α A₀ ⬝ᵥ Pi.single ∅ c₀ = c₀ * dualOf α A₀ ∅ := by
    rw [dotProduct, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · rw [Pi.single_eq_same, mul_comm]
    · intro S _ hSe
      rw [Pi.single_eq_of_ne hSe, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hdual_emp_ne : dualOf α A₀ ∅ ≠ 0 := by
    rw [dualOf, prodVec_apply]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    by_cases hr : r ∈ A₀
    · simp [hr, uPlusDualFull, genGoldenConj_ne_zero hα]
    · simp [hr, uMinusDualFull, genGoldenRatio_ne_zero hα]
  have hc₀_zero : c₀ = 0 := by
    rw [hd_single] at hd_A₀
    exact (mul_eq_zero.mp hd_A₀).resolve_right hdual_emp_ne
  have hop_diff0 :
      ∑ B : Finset (Fin n), (a B * (genGoldenPow α n B.card - lam)) • eigenProdVec α B = 0 := by
    rw [hop_diff, hc₀_zero, Pi.single_zero]
  have hcoeff_zero : ∀ B : Finset (Fin n), a B * (genGoldenPow α n B.card - lam) = 0 :=
    Fintype.linearIndependent_iff.mp (linearIndependent_eigenProdVec hα n) _ hop_diff0
  have ha_ne_card : ∀ B : Finset (Fin n), B.card ≠ i → a B = 0 := fun B hBne ↦ by
    have hpow_ne : genGoldenPow α n B.card - lam ≠ 0 := by
      refine sub_ne_zero.mpr fun heq ↦ hBne ?_
      have hBle : B.card ≤ n := by
        have := B.card_le_univ
        rwa [Fintype.card_fin] at this
      exact genGoldenPow_injOn hα n hBle (by omega : i ≤ n) heq
    exact (mul_eq_zero.mp (hcoeff_zero B)).resolve_right hpow_ne
  have ha_A₀_zero : a A₀ = 0 := by
    have hsum_empty :
        (∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard i, a B) = 0 := by
      have hemp := congrFun hxtilde_sum ∅
      rw [hxtilde_empty, Finset.sum_apply] at hemp
      simp only [Pi.smul_apply, smul_eq_mul, eigenProdVec_empty, mul_one] at hemp
      rw [← hemp]
      refine Finset.sum_subset (Finset.subset_univ _) fun B _ hB ↦ ?_
      rw [Finset.mem_powersetCard] at hB
      exact ha_ne_card B fun hc ↦ hB ⟨Finset.subset_univ B, hc⟩
    have hsum_const :
        (∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard i, a B) =
          (n.choose i : ℝ) * a A₀ := by
      have hcongr :
          (∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard i, a B) =
            ∑ _B ∈ (Finset.univ : Finset (Fin n)).powersetCard i, a A₀ :=
        Finset.sum_congr rfl fun B hB ↦ ha_const B (Finset.mem_powersetCard.mp hB).2
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_const] at hsum_empty
    have hchoose_ne : (n.choose i : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : i ≤ n)).ne'
    exact (mul_eq_zero.mp hsum_empty).resolve_left hchoose_ne
  have ha_all_zero : ∀ B : Finset (Fin n), a B = 0 := fun B ↦ by
    by_cases hBc : B.card = i
    · rw [ha_const B hBc, ha_A₀_zero]
    · exact ha_ne_card B hBc
  have hxtilde_zero : xtilde = 0 := by
    rw [← hxtilde_sum]
    exact Finset.sum_eq_zero fun B _ ↦ by simp [ha_all_zero B]
  apply hx_ne
  ext S
  rw [← hxtilde_supp S, hxtilde_zero, Pi.zero_apply, Pi.zero_apply]

/-- Integer-parameter specialization: for $m \ge 2$, $n \ge 2$, and $1 \le i \le n - 1$,
$\phi^i \xi^{n - i}$ is not a root of $(P[m, n]).\mathrm{charpoly}$. -/
theorem not_isRoot_charpoly_quotientP_genGoldenPow {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (n - 1)) :
    ¬ (quotientP m n).charpoly.IsRoot (genGoldenPow (m : ℝ) n i) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientP_eq_quotientPReal (by omega : 1 ≤ m)]
  exact not_isRoot_charpoly_quotientPReal_genGoldenPow hm1 hn hi

/-- For $m \ge 2$ and $n \ge 2$, the root sets of $(P[m, n]).\mathrm{charpoly}$ and
$(-Q[m, n]).\mathrm{charpoly}$ are disjoint. -/
theorem disjoint_roots_quotientP_neg_quotientQ {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    Disjoint {μ : ℝ | (quotientP m n).charpoly.IsRoot μ}
      {μ : ℝ | (-quotientQ m n).charpoly.IsRoot μ} := by
  rw [Set.disjoint_left]
  intro μ hP hQ
  rw [Set.mem_ofPred_eq, isRoot_charpoly_neg_quotientQ_iff hm hn] at hQ
  rcases hQ with ⟨i, hi, rfl⟩
  exact not_isRoot_charpoly_quotientP_genGoldenPow hm hn hi hP

end DisjointQuotientSpectra

/-! ### 2. Simplicity of Quotient Eigenvalues and Full Spectrum of $\Gamma(\mathbb{F}_m^n)$ -/

section FullSpectrumZDG

private lemma rootMultiplicity_prod_X_sub_C_pow {ι : Type*} (s : Finset ι)
    (r : ι → ℝ) (e : ι → ℕ) (μ : ℝ) :
    Polynomial.rootMultiplicity μ
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) ^ e i) =
      ∑ i ∈ s, if μ = r i then e i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hne1 : ((Polynomial.X - Polynomial.C (r a)) ^ e a) ≠ 0 :=
        ((Polynomial.monic_X_sub_C (r a)).pow (e a)).ne_zero
      have hne2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) ^ e i) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ fun i _ ↦
          (Polynomial.monic_X_sub_C (r i)).pow (e i)).ne_zero
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2), ih]
      by_cases hμ : μ = r a
      · subst hμ
        simp [Polynomial.rootMultiplicity_X_sub_C_pow]
      · have hnot : ¬ ((Polynomial.X - Polynomial.C (r a)) ^ e a).IsRoot μ := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          exact pow_ne_zero (e a) (sub_ne_zero.mpr hμ)
        rw [Polynomial.rootMultiplicity_eq_zero hnot]
        simp [hμ]

private lemma rootMultiplicity_X_pow_real (k : ℕ) (μ : ℝ) :
    Polynomial.rootMultiplicity μ ((Polynomial.X : ℝ[X]) ^ k) = if μ = 0 then k else 0 := by
  have hX : ((Polynomial.X : ℝ[X]) ^ k) = (Polynomial.X - Polynomial.C (0 : ℝ)) ^ k := by simp
  rw [hX]
  by_cases hμ : μ = 0
  · subst hμ
    rw [Polynomial.rootMultiplicity_X_sub_C_pow]
    simp
  · have hnot : ¬ ((Polynomial.X - Polynomial.C (0 : ℝ)) ^ k).IsRoot μ := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_zero]
      exact pow_ne_zero k hμ
    rw [Polynomial.rootMultiplicity_eq_zero hnot]
    simp [hμ]

/-- Every eigenvalue of $P[\mathrm{card}\, F, n]$ ($n \ge 2$) for a finite field $F$ is simple
(`rootMultiplicity = 1`) and nonzero. -/
theorem rootMultiplicity_charpoly_quotientP_eq_one {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) {μ : ℝ}
    (hμ : (quotientP (Fintype.card F) n).charpoly.IsRoot μ) :
    Polynomial.rootMultiplicity μ (quotientP (Fintype.card F) n).charpoly = 1 ∧ μ ≠ 0 := by
  classical
  let p := (quotientP (Fintype.card F) n).charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic _
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_deg : p.natDegree = n - 1 := by
    dsimp only [p]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmain_eq := (mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots (F := F) hn).1
  have hmain_ne := (mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots (F := F) hn).2
  have hncard := ncard_mainEigenvalues_zeroDivisorGraph (F := F) hn
  rw [hmain_eq] at hncard
  have hset_eq : {x : ℝ | p.IsRoot x} = (p.roots.toFinset : Set ℝ) := by
    ext x
    simp [Polynomial.mem_roots hp_ne]
  rw [hset_eq, Set.ncard_coe_finset] at hncard
  have hdedup_card : Multiset.card p.roots.dedup = n - 1 := by
    rw [← Multiset.card_toFinset, hncard]
  have hroots_le : Multiset.card p.roots ≤ n - 1 := by
    rw [← hp_deg]
    exact Polynomial.card_roots' p
  have hdedup_eq : p.roots.dedup = p.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.dedup_le p.roots) (by omega)
  have hnodup : p.roots.Nodup := Multiset.dedup_eq_self.mp hdedup_eq
  have hmem_roots : μ ∈ p.roots := (Polynomial.mem_roots hp_ne).mpr hμ
  have hmult : Polynomial.rootMultiplicity μ p = 1 := by
    rw [← Polynomial.count_roots]
    exact Multiset.count_eq_one_of_mem hnodup hmem_roots
  have hne0 : μ ≠ 0 := by
    apply hmain_ne μ
    rw [hmain_eq]
    exact hμ
  exact ⟨hmult, hne0⟩

/-- Every eigenvalue of $-Q[m, n]$ ($m \ge 2$, $n \ge 2$) is simple (`rootMultiplicity = 1`) and
nonzero. -/
theorem rootMultiplicity_charpoly_neg_quotientQ_eq_one {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n)
    {μ : ℝ} (hμ : (-quotientQ m n).charpoly.IsRoot μ) :
    Polynomial.rootMultiplicity μ (-quotientQ m n).charpoly = 1 ∧ μ ≠ 0 := by
  classical
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  obtain ⟨i₀, hi₀, rfl⟩ := (isRoot_charpoly_neg_quotientQ_iff hm hn μ).mp hμ
  have hne0 : genGoldenPow (m : ℝ) n i₀ ≠ 0 := genGoldenPow_ne_zero hm1 n i₀
  rw [quotientQ_eq_quotientQReal (by omega : 1 ≤ m) n, charpoly_neg_quotientQReal hm1 hn]
  have hpow1 :
      (∏ i ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X - Polynomial.C (genGoldenPow (m : ℝ) n i))) =
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X - Polynomial.C (genGoldenPow (m : ℝ) n i)) ^ 1 := by
    simp
  rw [hpow1, rootMultiplicity_prod_X_sub_C_pow]
  have hsum :
      (∑ i ∈ Finset.Icc 1 (n - 1),
          if genGoldenPow (m : ℝ) n i₀ = genGoldenPow (m : ℝ) n i then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i hi hne
      have hi_le : i ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi).2 (Nat.sub_le n 1)
      have hi₀_le : i₀ ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi₀).2 (Nat.sub_le n 1)
      have hval_ne : genGoldenPow (m : ℝ) n i₀ ≠ genGoldenPow (m : ℝ) n i :=
        fun h ↦ hne (genGoldenPow_injOn hm1 n hi₀_le hi_le h).symm
      simp [hval_ne]
    · exact fun h ↦ absurd hi₀ h
  exact ⟨hsum, hne0⟩

/-- Every eigenvalue of $Q[m, n]$ ($m \ge 2$, $n \ge 2$) is simple (`rootMultiplicity = 1`) and
nonzero. -/
theorem rootMultiplicity_charpoly_quotientQ_eq_one {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n)
    {μ : ℝ} (hμ : (quotientQ m n).charpoly.IsRoot μ) :
    Polynomial.rootMultiplicity μ (quotientQ m n).charpoly = 1 ∧ μ ≠ 0 := by
  classical
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientQ_eq_quotientQReal (by omega : 1 ≤ m) n, charpoly_quotientQReal hm1 hn] at hμ ⊢
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi₀_eq
  subst hi₀_eq
  have hne0 : -genGoldenPow (m : ℝ) n i₀ ≠ 0 := neg_ne_zero.mpr (genGoldenPow_ne_zero hm1 n i₀)
  have hpow1 :
      (∏ i ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X - Polynomial.C (-genGoldenPow (m : ℝ) n i))) =
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X - Polynomial.C (-genGoldenPow (m : ℝ) n i)) ^ 1 := by
    simp
  rw [hpow1, rootMultiplicity_prod_X_sub_C_pow]
  have hsum :
      (∑ i ∈ Finset.Icc 1 (n - 1),
          if -genGoldenPow (m : ℝ) n i₀ = -genGoldenPow (m : ℝ) n i then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i hi hne
      have hi_le : i ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi).2 (Nat.sub_le n 1)
      have hi₀_le : i₀ ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi₀).2 (Nat.sub_le n 1)
      have hval_ne : -genGoldenPow (m : ℝ) n i₀ ≠ -genGoldenPow (m : ℝ) n i :=
        fun h ↦ hne (genGoldenPow_injOn hm1 n hi₀_le hi_le (neg_injective h)).symm
      simp [hval_ne]
    · exact fun h ↦ absurd hi₀ h
  exact ⟨hsum, hne0⟩

/-- Complete characteristic polynomial factorization of $\Gamma(\mathbb{F}_m^n)$ for any finite
field $F$ ($m = |F| \ge 2$) and integer $n \ge 2$:
$$\chi_{\Gamma(\mathbb{F}_m^n)}(X) = \chi_{P[m, n]}(X) \cdot
  \left(\prod_{i=1}^{n-1} (X - \phi^i \xi^{n - i})^{\binom{n}{i} - 1}\right) \cdot
  X^{m^n - (m - 1)^n - 1 - (2^n - 2)}.$$ -/
theorem charpoly_zeroDivisorGraph_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) :
    ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly =
      (quotientP (Fintype.card F) n).charpoly *
        (∏ i ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X -
            Polynomial.C (genGoldenPow (Fintype.card F : ℝ) n i)) ^ (n.choose i - 1)) *
        Polynomial.X ^
          (Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2)) := by
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
  rw [charpoly_zeroDivisorGraph_eq_charpoly_subsetQuotient_mul (F := F) (by omega : 1 ≤ n),
    subsetQuotient_eq_subsetQuotientReal (by omega : 1 ≤ Fintype.card F),
    charpoly_subsetQuotientReal hm1 hn,
    ← quotientP_eq_quotientPReal (by omega : 1 ≤ Fintype.card F)]

private lemma two_le_choose_of_mem_Icc {n i : ℕ} (hn : 2 ≤ n) (hi : i ∈ Finset.Icc 1 (n - 1)) :
    0 < n.choose i - 1 := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi2 : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
  have hge2 : 2 ≤ n.choose i := by
    have hcard : ((Finset.univ : Finset (Fin n)).powersetCard i).card = n.choose i := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    let A₁ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < i
    let A₂ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 1 ≤ r.1 ∧ r.1 < i + 1
    have hA₁_card : A₁.card = i := by
      have hbij : A₁.card = (Finset.range i).card :=
        Finset.card_bij (fun r _ ↦ r.1)
          (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hA₂_card : A₂.card = i := by
      have hbij : A₂.card = (Finset.range i).card :=
        Finset.card_bij (fun r _ ↦ r.1 - 1)
          (fun r hr ↦ by
            have := (Finset.mem_filter.mp hr).2
            exact Finset.mem_range.mpr (by omega))
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hr₁).2
            have h2 := (Finset.mem_filter.mp hr₂).2
            exact Fin.ext (by omega))
          (fun k hk ↦ ⟨⟨k + 1, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change 1 ≤ k + 1 ∧ k + 1 < i + 1
              have := Finset.mem_range.mp hk
              omega⟩,
            by change (k + 1) - 1 = k; omega⟩)
      rw [hbij, Finset.card_range]
    have hne : A₁ ≠ A₂ := by
      intro heq
      have h0A₁ : (⟨0, by omega⟩ : Fin n) ∈ A₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
      rw [heq, Finset.mem_filter] at h0A₁
      exact absurd h0A₁.2.1 (by simp)
    exact Finset.one_lt_card.mpr
      ⟨A₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₁_card⟩,
       A₂, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₂_card⟩, hne⟩
  omega

/-- Exact root multiplicity of every real number in the characteristic polynomial of
$\Gamma(\mathbb{F}_m^n)$ ($n \ge 2$). -/
theorem rootMultiplicity_charpoly_zeroDivisorGraph {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    Polynomial.rootMultiplicity μ
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly =
      Polynomial.rootMultiplicity μ (quotientP (Fintype.card F) n).charpoly +
        (∑ i ∈ Finset.Icc 1 (n - 1),
          if μ = genGoldenPow (Fintype.card F : ℝ) n i then n.choose i - 1 else 0) +
        if μ = 0 then Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2) else 0 := by
  classical
  let m := Fintype.card F
  let pP := (quotientP m n).charpoly
  let pQ : ℝ[X] := ∏ i ∈ Finset.Icc 1 (n - 1),
    (Polynomial.X - Polynomial.C (genGoldenPow (m : ℝ) n i)) ^ (n.choose i - 1)
  let e₀ := m ^ n - (m - 1) ^ n - 1 - (2 ^ n - 2)
  have hpP_ne : pP ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hpQ_ne : pQ ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun i _ ↦
    (Polynomial.monic_X_sub_C _).pow _).ne_zero
  have hpX_ne : (Polynomial.X : ℝ[X]) ^ e₀ ≠ 0 := (Polynomial.monic_X_pow e₀).ne_zero
  rw [charpoly_zeroDivisorGraph_eq (F := F) hn]
  change Polynomial.rootMultiplicity μ (pP * pQ * Polynomial.X ^ e₀) = _
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hpP_ne hpQ_ne) hpX_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hpP_ne hpQ_ne),
    rootMultiplicity_prod_X_sub_C_pow, rootMultiplicity_X_pow_real]

/-- Complete spectrum and algebraic multiplicities of $\Gamma(\mathbb{F}_m^n)$ in the regime
$m = |F| \ge 3$ and $n \ge 2$:
1. The root set of $\chi_{\Gamma(\mathbb{F}_m^n)}$ is the disjoint union of the roots of
   $\chi_{P[m, n]}$, the roots of $\chi_{-Q[m, n]}$, and $\{0\}$.
2. Every root of $\chi_{P[m, n]}$ has multiplicity $1$.
3. Every root $\phi^i \xi^{n - i}$ ($1 \le i \le n - 1$) of $\chi_{-Q[m, n]}$ has multiplicity
   $\binom{n}{i} - 1 \ge 1$.
4. $0$ is a root of multiplicity $m^n - (m - 1)^n - 1 - (2^n - 2) > 0$. -/
theorem spectrum_zeroDivisorGraph_of_three_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hm : 3 ≤ Fintype.card F) {n : ℕ} (hn : 2 ≤ n) :
    let m := Fintype.card F
    let χG := ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly
    ({μ : ℝ | χG.IsRoot μ} =
        {μ : ℝ | (quotientP m n).charpoly.IsRoot μ} ∪
          {μ : ℝ | (-quotientQ m n).charpoly.IsRoot μ} ∪ {0}) ∧
      (∀ μ : ℝ, (quotientP m n).charpoly.IsRoot μ →
        Polynomial.rootMultiplicity μ χG = 1) ∧
      (∀ i ∈ Finset.Icc 1 (n - 1),
        Polynomial.rootMultiplicity (genGoldenPow (m : ℝ) n i) χG = n.choose i - 1 ∧
          0 < n.choose i - 1) ∧
      (Polynomial.rootMultiplicity 0 χG = m ^ n - (m - 1) ^ n - 1 - (2 ^ n - 2) ∧
        0 < m ^ n - (m - 1) ^ n - 1 - (2 ^ n - 2)) := by
  classical
  dsimp only
  have hm2 : 2 ≤ Fintype.card F := by omega
  have hm1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
  have hχG_ne : ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have he₀_pos : 0 < Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2) :=
    card_sub_pos_of_three_le hm hn
  have hmultP : ∀ μ : ℝ, (quotientP (Fintype.card F) n).charpoly.IsRoot μ →
      Polynomial.rootMultiplicity μ
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly = 1 := by
    intro μ hμ
    obtain ⟨hm1_P, hμ_ne0⟩ := rootMultiplicity_charpoly_quotientP_eq_one (F := F) hn hμ
    rw [rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn μ, hm1_P]
    have hsum0 :
        (∑ i ∈ Finset.Icc 1 (n - 1),
          if μ = genGoldenPow (Fintype.card F : ℝ) n i then n.choose i - 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : μ ≠ genGoldenPow (Fintype.card F : ℝ) n i := by
        rintro rfl
        exact not_isRoot_charpoly_quotientP_genGoldenPow hm2 hn hi hμ
      simp [hne]
    rw [hsum0]
    simp [hμ_ne0]
  have hmultQ : ∀ i ∈ Finset.Icc 1 (n - 1),
      Polynomial.rootMultiplicity (genGoldenPow (Fintype.card F : ℝ) n i)
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly = n.choose i - 1 ∧
        0 < n.choose i - 1 := by
    intro i₀ hi₀
    refine ⟨?_, two_le_choose_of_mem_Icc hn hi₀⟩
    have hnotP :
        ¬ (quotientP (Fintype.card F) n).charpoly.IsRoot
          (genGoldenPow (Fintype.card F : ℝ) n i₀) :=
      not_isRoot_charpoly_quotientP_genGoldenPow hm2 hn hi₀
    have hne0 : genGoldenPow (Fintype.card F : ℝ) n i₀ ≠ 0 := genGoldenPow_ne_zero hm1 n i₀
    rw [rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn,
      Polynomial.rootMultiplicity_eq_zero hnotP]
    have hsum :
        (∑ i ∈ Finset.Icc 1 (n - 1),
          if genGoldenPow (Fintype.card F : ℝ) n i₀ = genGoldenPow (Fintype.card F : ℝ) n i then
            n.choose i - 1 else 0) = n.choose i₀ - 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i hi hne
        have hi_le : i ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi).2 (Nat.sub_le n 1)
        have hi₀_le : i₀ ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi₀).2 (Nat.sub_le n 1)
        have hval_ne :
            genGoldenPow (Fintype.card F : ℝ) n i₀ ≠ genGoldenPow (Fintype.card F : ℝ) n i :=
          fun h ↦ hne (genGoldenPow_injOn hm1 n hi₀_le hi_le h).symm
        simp [hval_ne]
      · exact fun h ↦ absurd hi₀ h
    rw [hsum]
    simp [hne0]
  have hmult0 :
      Polynomial.rootMultiplicity 0
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly =
        Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2) := by
    have hnotP0 : ¬ (quotientP (Fintype.card F) n).charpoly.IsRoot 0 := by
      intro h0
      exact (rootMultiplicity_charpoly_quotientP_eq_one (F := F) hn h0).2 rfl
    rw [rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn 0,
      Polynomial.rootMultiplicity_eq_zero hnotP0]
    have hsum0 :
        (∑ i ∈ Finset.Icc 1 (n - 1),
          if (0 : ℝ) = genGoldenPow (Fintype.card F : ℝ) n i then n.choose i - 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [(genGoldenPow_ne_zero hm1 n i).symm]
    rw [hsum0]
    simp
  refine ⟨?_, hmultP, hmultQ, ⟨hmult0, he₀_pos⟩⟩
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    ← Polynomial.rootMultiplicity_pos hχG_ne]
  constructor
  · intro hpos
    rw [rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn μ] at hpos
    by_cases hμ0 : μ = 0
    · exact Or.inr hμ0
    · by_cases hP : (quotientP (Fintype.card F) n).charpoly.IsRoot μ
      · exact Or.inl (Or.inl hP)
      · rw [Polynomial.rootMultiplicity_eq_zero hP] at hpos
        simp only [hμ0, ↓reduceIte, zero_add, add_zero] at hpos
        have hex : ∃ i ∈ Finset.Icc 1 (n - 1),
            (if μ = genGoldenPow (Fintype.card F : ℝ) n i then n.choose i - 1 else 0) ≠ 0 := by
          by_contra hno
          push Not at hno
          rw [Finset.sum_eq_zero hno] at hpos
          omega
        obtain ⟨i, hi, hne⟩ := hex
        by_cases heq : μ = genGoldenPow (Fintype.card F : ℝ) n i
        · exact Or.inl (Or.inr ((isRoot_charpoly_neg_quotientQ_iff hm2 hn μ).mpr ⟨i, hi, heq⟩))
        · simp [heq] at hne
  · rintro ((hP | hQ) | rfl)
    · rw [hmultP μ hP]
      omega
    · obtain ⟨i, hi, rfl⟩ := (isRoot_charpoly_neg_quotientQ_iff hm2 hn μ).mp hQ
      rw [(hmultQ i hi).1]
      exact (hmultQ i hi).2
    · rw [hmult0]
      exact he₀_pos

/-- Complete spectrum and algebraic multiplicities of $\Gamma(\mathbb{F}_2^n)$ in the Boolean
regime $m = |F| = 2$ and $n \ge 2$:
1. The root set of $\chi_{\Gamma(\mathbb{F}_2^n)}$ is the disjoint union of the roots of
   $\chi_{P[2, n]}$ and the roots of $\chi_{-Q[2, n]}$ ($0$ is NOT an eigenvalue).
2. Every root of $\chi_{P[2, n]}$ has multiplicity $1$.
3. Every root $\phi^i \xi^{n - i}$ ($1 \le i \le n - 1$) of $\chi_{-Q[2, n]}$ has multiplicity
   $\binom{n}{i} - 1 \ge 1$.
4. $0$ has multiplicity $0$ (`¬ χG.IsRoot 0`). -/
theorem spectrum_zeroDivisorGraph_card_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hm : Fintype.card F = 2) {n : ℕ} (hn : 2 ≤ n) :
    let χG := ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly
    ({μ : ℝ | χG.IsRoot μ} =
        {μ : ℝ | (quotientP 2 n).charpoly.IsRoot μ} ∪
          {μ : ℝ | (-quotientQ 2 n).charpoly.IsRoot μ}) ∧
      (∀ μ : ℝ, (quotientP 2 n).charpoly.IsRoot μ →
        Polynomial.rootMultiplicity μ χG = 1) ∧
      (∀ i ∈ Finset.Icc 1 (n - 1),
        Polynomial.rootMultiplicity (genGoldenPow 2 n i) χG = n.choose i - 1 ∧
          0 < n.choose i - 1) ∧
      ¬ χG.IsRoot 0 := by
  classical
  dsimp only
  have hχG_ne : ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hm2 : (2 : ℕ) ≤ 2 := le_rfl
  have hm1 : (1 : ℝ) < 2 := by norm_num
  have he₀_zero : Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 - (2 ^ n - 2) = 0 := by
    rw [hm]
    exact card_sub_two_eq_zero (by omega : 1 ≤ n)
  have hmultP : ∀ μ : ℝ, (quotientP 2 n).charpoly.IsRoot μ →
      Polynomial.rootMultiplicity μ
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly = 1 := by
    intro μ hμ
    have hμ' : (quotientP (Fintype.card F) n).charpoly.IsRoot μ := by rwa [hm]
    obtain ⟨hm1_P, _⟩ := rootMultiplicity_charpoly_quotientP_eq_one (F := F) hn hμ'
    rw [rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn μ, hm1_P, he₀_zero]
    have hsum0 :
        (∑ i ∈ Finset.Icc 1 (n - 1),
          if μ = genGoldenPow (Fintype.card F : ℝ) n i then n.choose i - 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hm]
      have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast2]
      have hne : μ ≠ genGoldenPow 2 n i := by
        rintro rfl
        have hnot := not_isRoot_charpoly_quotientP_genGoldenPow hm2 hn hi
        rw [hcast2] at hnot
        exact hnot hμ
      simp [hne]
    rw [hsum0]
    simp
  have hmultQ : ∀ i ∈ Finset.Icc 1 (n - 1),
      Polynomial.rootMultiplicity (genGoldenPow 2 n i)
        ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly = n.choose i - 1 ∧
        0 < n.choose i - 1 := by
    intro i₀ hi₀
    refine ⟨?_, two_le_choose_of_mem_Icc hn hi₀⟩
    have hnotP : ¬ (quotientP (Fintype.card F) n).charpoly.IsRoot (genGoldenPow 2 n i₀) := by
      rw [hm]
      simpa using not_isRoot_charpoly_quotientP_genGoldenPow hm2 hn hi₀
    rw [rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn,
      Polynomial.rootMultiplicity_eq_zero hnotP, he₀_zero, hm]
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast2]
    have hsum :
        (∑ i ∈ Finset.Icc 1 (n - 1),
          if genGoldenPow 2 n i₀ = genGoldenPow 2 n i then
            n.choose i - 1 else 0) = n.choose i₀ - 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i hi hne
        have hi_le : i ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi).2 (Nat.sub_le n 1)
        have hi₀_le : i₀ ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi₀).2 (Nat.sub_le n 1)
        have hval_ne : genGoldenPow 2 n i₀ ≠ genGoldenPow 2 n i :=
          fun h ↦ hne (genGoldenPow_injOn hm1 n hi₀_le hi_le h).symm
        simp [hval_ne]
      · exact fun h ↦ absurd hi₀ h
    rw [hsum]
    simp
  have hnot0 : ¬ ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ).charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos hχG_ne,
      rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn 0, he₀_zero]
    have hnotP0 : ¬ (quotientP (Fintype.card F) n).charpoly.IsRoot 0 := by
      intro h0
      exact (rootMultiplicity_charpoly_quotientP_eq_one (F := F) hn h0).2 rfl
    rw [Polynomial.rootMultiplicity_eq_zero hnotP0, hm]
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast2]
    have hsum0 :
        (∑ i ∈ Finset.Icc 1 (n - 1),
          if (0 : ℝ) = genGoldenPow 2 n i then n.choose i - 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [(genGoldenPow_ne_zero hm1 n i).symm]
    rw [hsum0]
    simp
  refine ⟨?_, hmultP, hmultQ, hnot0⟩
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_union, ← Polynomial.rootMultiplicity_pos hχG_ne]
  constructor
  · intro hpos
    rw [rootMultiplicity_charpoly_zeroDivisorGraph (F := F) hn μ, he₀_zero, hm] at hpos
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast2] at hpos
    by_cases hP : (quotientP 2 n).charpoly.IsRoot μ
    · exact Or.inl hP
    · rw [Polynomial.rootMultiplicity_eq_zero hP] at hpos
      simp only [ite_self, zero_add, add_zero] at hpos
      have hex : ∃ i ∈ Finset.Icc 1 (n - 1),
          (if μ = genGoldenPow 2 n i then n.choose i - 1 else 0) ≠ 0 := by
        by_contra hno
        push Not at hno
        rw [Finset.sum_eq_zero hno] at hpos
        omega
      obtain ⟨i, hi, hne⟩ := hex
      by_cases heq : μ = genGoldenPow 2 n i
      · refine Or.inr ((isRoot_charpoly_neg_quotientQ_iff hm2 hn μ).mpr ⟨i, hi, ?_⟩)
        simpa [hcast2] using heq
      · simp [heq] at hne
  · rintro (hP | hQ)
    · rw [hmultP μ hP]
      omega
    · obtain ⟨i, hi, heq⟩ := (isRoot_charpoly_neg_quotientQ_iff hm2 hn μ).mp hQ
      have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast2] at heq
      subst heq
      rw [(hmultQ i hi).1]
      exact (hmultQ i hi).2

/-- Primality witness for `2` enabling `Field (ZMod 2)` in Boolean-case specializations. -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete counterexample on `Fin 2 → ZMod 2` ($K_2$) witnessing that $0$ is not an eigenvalue in
the Boolean case $m = 2$, $n = 2$. -/
theorem not_isRoot_zero_charpoly_zeroDivisorGraph_zmod2_fin2 :
    ¬ ((SimpleGraph.zeroDivisorGraph (Fin 2 → ZMod 2)).adjMatrix ℝ).charpoly.IsRoot 0 :=
  (spectrum_zeroDivisorGraph_card_two (F := ZMod 2) (ZMod.card 2) (le_rfl : 2 ≤ 2)).2.2.2

end FullSpectrumZDG

end Papers.arxiv_2604_26603
