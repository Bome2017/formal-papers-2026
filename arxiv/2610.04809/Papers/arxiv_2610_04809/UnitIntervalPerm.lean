module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04809.StarMerge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Permanental Inequalities for Unit Interval Orders, Modulo-`s` Chains, and Open Problems

Formalizes Sections 5, 6 (second half), and 10 of Sihong Pan, Mark Skandera, and Jiayuan Wang,
*From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
Bruhat-Increasing Bijections* (`arXiv:2610.04809`), proved under standard Lean axioms.

## Main declarations

- `DescendingStarNetwork.card_pathFamily_even_odd_le_prefix`,
  `IsAntiAdjUIO.permanent_even_odd_le_prefix`,
  `IsAntiAdjUIO.permanent_toRing_even_odd_le_prefix`,
  `IsARLabeling.permanent_even_odd_le_prefix`: Theorem 5.1, comparing the
  even/odd complementary permanent product against any prefix/suffix split `[h]`, `[h + 1, n]`.
- `DescendingStarNetwork.card_pathFamily_even_odd_le_compl_singleton`,
  `IsAntiAdjUIO.permanent_even_odd_le_compl_singleton`,
  `IsAntiAdjUIO.permanent_toRing_even_odd_le_compl_singleton`,
  `IsARLabeling.permanent_even_odd_le_compl_singleton`: Theorem 5.2,
  comparing the even/odd product against `{i}ᶜ` and `{i}`.
- `counterexampleM`, `isTotallyNonneg_counterexampleM`, `counterexampleM_perm_diff`,
  `counterexampleM_refutes_compl_singleton`: the $4 \times 4$ totally nonnegative matrix $M(k)$
  (`k ≥ 0`) showing that Theorem 5.2 does not extend to general TNN matrices.
- `residueFinset`, `card_pathFamily_residueFinset_mul_prod`,
  `card_pathFamily_residueFinset_eq_div`, `example_residueFinset_thirteen`: residue-class
  submatrix path-family counting and the `n = 13` example.
- `DescendingStarNetwork.prod_card_pathFamily_residueFinset_anti_succ`,
  `IsAntiAdjUIO.prod_permanent_residueFinset_anti_succ`,
  `IsAntiAdjUIO.prod_permanent_residueFinset_anti`, `example_chain_nine`,
  `IsAntiAdjUIO.prod_permanent_residueFinset_le_prefix`,
  `IsAntiAdjUIO.prod_permanent_residueFinset_le_compl_singleton`: Theorem 6.4 and its two
  combining corollaries (Corollaries 6.5–6.6).
- `ThreeBlockModThreeConjecture`: the three-block modulo-`3` open conjecture from Section 10
  (`Prop` definition, not an axiom).

## Source correspondence

- Section 5: Theorem 5.1, Theorem 5.2, and the $M(k)$
  counterexample (`main.tex:3030-3056`).
- Section 6 (part 2): Lemma 6.3, $n = 13$ example
  (`main.tex:3142-3211`), Theorem 6.4, $9 \times 9$ chain
  (`main.tex:3233-3243`), and Corollaries 6.5–6.6 (`main.tex:3318-3329`).
- Section 10: Conjecture 10.1 (`ThreeBlockModThreeConjecture`,
  `main.tex:6356-6365`).

## Formalization Notes

None in these sections (Theorem 5.1 relies on the repaired proof of Corollary 3.20 in
`Papers/arxiv_2610_04809/StarCorollaries.lean`; see `Papers/arxiv_2610_04809/README.md`).
-/

public section

open Finset Matrix TauCeti
open scoped Nat

namespace Papers.arxiv_2610_04809

/-! ### 1. Bridges between `IsAntiAdjUIO`, `toRing`, `DescendingStarNetwork`, and `PathFamily` -/

section Bridges

private lemma permanent_toRing_submatrix_eq {n : ℕ} (R : Type*) [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) ℕ) (S : Finset (Fin n)) :
    ((IsAntiAdjUIO.toRing R A).submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      (((A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent : ℕ) : R) := by
  simp only [IsAntiAdjUIO.toRing_submatrix, Matrix.permanent, Matrix.map_apply, Nat.cast_sum,
    Nat.cast_prod]

private lemma permanent_submatrix_eq_card_pathFamily {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) (S : Finset (Fin n)) :
    (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      Nat.card ((antiadjToDSN hA).PathFamily S S rfl) := by
  rw [permanent_submatrix_psiMap_eq hA S, ← pathMatrix_antiadjToDSN hA,
    (antiadjToDSN hA).permanent_pathMatrix_submatrix S S rfl]

private lemma permanent_toRing_submatrix_eq_card_pathFamily {n : ℕ} (R : Type*) [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) (S : Finset (Fin n)) :
    ((IsAntiAdjUIO.toRing R A).submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      (Nat.card ((antiadjToDSN hA).PathFamily S S rfl) : R) := by
  rw [permanent_toRing_submatrix_eq, permanent_submatrix_eq_card_pathFamily hA S]

private lemma prod_permanent_toRing_eq {n : ℕ} (R : Type*) [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n)) :
    (∏ i ∈ s, ((IsAntiAdjUIO.toRing R A).submatrix ((f i).orderEmbOfFin rfl)
        ((f i).orderEmbOfFin rfl)).permanent) =
      ((∏ i ∈ s, Nat.card ((antiadjToDSN hA).PathFamily (f i) (f i) rfl) : ℕ) : R) := by
  simp_rw [permanent_toRing_submatrix_eq_card_pathFamily R hA, Nat.cast_prod]

private lemma permanent_submatrix_cast {n m : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hm : S.card = m)
    {g : Fin m → Fin n} (hg : ∀ i : Fin m, S.orderEmbOfFin rfl (Fin.cast hm.symm i) = g i) :
    (M.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      (M.submatrix g g).permanent := by
  let e : Fin S.card ≃ Fin m := (Fin.castOrderIso hm).toEquiv
  have he_eq : (S.orderEmbOfFin rfl) = g ∘ e := by
    ext i; rw [Function.comp_apply, ← hg (e i)]; rfl
  rw [he_eq]
  simp only [Matrix.permanent, Matrix.submatrix_apply, Function.comp_apply]
  rw [← (e.permCongr).sum_comp fun σ ↦ ∏ i : Fin m, M (g (σ i)) (g i)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact Fintype.prod_equiv e (fun x ↦ M (g (e (σ x))) (g (e x)))
    (fun y ↦ M (g ((e.permCongr σ) y)) (g y))
    fun x ↦ by simp [Equiv.permCongr_apply]

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  refine funext fun x ↦ Fin.ext ?_
  have h1 : ∀ a : Fin n, a.val ≤ (f a).val := fun a ↦ hf.id_le a
  have h2 : ∀ d : ℕ, ∀ a : Fin n, a.val + d = n - 1 → (f a).val ≤ a.val := by
    intro d; induction d with
    | zero => intro a ha; have := (f a).isLt; omega
    | succ d ih =>
      intro a ha
      have ha1 : a.val + 1 < n := by omega
      have hlt := hf (show a < ⟨a.val + 1, ha1⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have hih := ih ⟨a.val + 1, ha1⟩ (by dsimp only; omega)
      dsimp only at hlt hih; omega
  have hle1 := h1 x
  have hle2 := h2 (n - 1 - x.val) x (by omega)
  change (f x).val = x.val
  omega

private lemma permanent_submatrix_univ {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) :
    (M.submatrix ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)
      ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)).permanent = M.permanent := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  let f : Fin n → Fin n :=
    fun x ↦ (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl (Fin.cast hcard.symm x)
  have hf : StrictMono f := fun a b hab ↦
    ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl).strictMono hab
  have hfid : f = id := strictMono_fin_eq_id hf
  rw [permanent_submatrix_cast M Finset.univ hcard (fun i ↦ congrFun hfid i)]
  congr 1

end Bridges

/-! ### 2. Theorem 5.1: Even/Odd Product vs Prefix/Suffix Cut -/

section MainTheoremOne

/-- When no interval `[c, d]` of `F` contains `[h, h + 1]` (in 1-based coordinates, i.e., no
interval satisfies `c < h ≤ d` in 0-based coordinates), `F.pathMatrix` vanishes between
`prefixFinset n h` and `(prefixFinset n h)ᶜ`, so the complementary prefix permanent product equals
`|\Pi_{[n],[n]}(F)|`. -/
theorem card_pathFamily_prefix_mul_compl_eq_univ_of_not_contains_cut {n : ℕ}
    (F : DescendingStarNetwork n) {h : ℕ}
    (hno : ¬ ∃ iv ∈ F.intervals, iv.1.val < h ∧ h ≤ iv.2.val) :
    Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
        Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) =
      Nat.card (F.PathFamily Finset.univ Finset.univ rfl) := by
  rw [← F.permanent_pathMatrix_submatrix (prefixFinset n h) (prefixFinset n h) rfl,
    ← F.permanent_pathMatrix_submatrix (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl,
    ← F.permanent_pathMatrix_submatrix Finset.univ Finset.univ rfl,
    permanent_submatrix_mul_compl]
  have hdiag : ∀ i j : Fin n, i.val < h → h ≤ j.val → F.pathMatrix i j = 0 := by
    intro i j hi hj
    have hij : i ≤ j := Fin.le_def.mpr (by omega)
    exact (F.pathMatrix_eq_zero_or_one i j).resolve_right fun h1 ↦ by
      obtain ⟨iv, hiv, h1i, hj2⟩ := (F.pathMatrix_eq_one_iff_of_le hij).mp h1
      exact hno ⟨iv, hiv, (Fin.le_def.mp h1i).trans_lt hi, hj.trans (Fin.le_def.mp hj2)⟩
  have huniv : (F.pathMatrix.submatrix (Finset.univ.orderEmbOfFin rfl)
      (Finset.univ.orderEmbOfFin rfl)).permanent =
      ∑ w : Equiv.Perm (Fin n), ∏ i : Fin n, F.pathMatrix i (w i) := by
    rw [permanent_submatrix_univ, ← Matrix.permanent_transpose, Matrix.permanent]
    simp [Matrix.transpose_apply]
  rw [huniv]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_not ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixFinset, not_forall] at hw_not
  obtain ⟨i, hi, hwi⟩ := hw_not
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hdiag i (w i) hi (not_lt.mp hwi))

/-- For every descending star network `F`, $|\Pi_{J,J}(F)| \cdot |\Pi_{\bar J,\bar J}(F)| \le
|\Pi_{[n],[n]}(F)|$ where $J = [n] \cap 2\mathbb{Z}$. -/
theorem card_pathFamily_even_odd_le_univ {n : ℕ} (F : DescendingStarNetwork n) :
    Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
      Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl) ≤
    Nat.card (F.PathFamily Finset.univ Finset.univ rfl) := by
  have hev := card_pathFamily_even_odd_mul_prod F
  have huniv := card_pathFamily_univ_mul_prod F
  set LHS := Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
    Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl)
  set RHS := Nat.card (F.PathFamily Finset.univ Finset.univ rfl)
  let hm (t : Fin F.intervals.length) := (F.starSize t / 2)! * ((F.starSize t + 1) / 2)!
  let hk (t : Fin (F.intervals.length - 1)) :=
    (F.starOverlap t / 2)! * ((F.starOverlap t + 1) / 2)!
  let K := ∏ t : Fin (F.intervals.length - 1), (F.starOverlap t)!
  let H := ∏ t : Fin (F.intervals.length - 1), hk t
  have hK_pos : 0 < K := Finset.prod_pos fun t _ ↦ Nat.factorial_pos _
  have hH_pos : 0 < H := Finset.prod_pos fun t _ ↦
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  suffices hmul : LHS * (H * K) ≤ RHS * (H * K) from
    Nat.le_of_mul_le_mul_right hmul (mul_pos hH_pos hK_pos)
  rcases Nat.eq_zero_or_pos F.intervals.length with hlen | hlen
  · have h1 : (∏ t : Fin F.intervals.length, hm t) = 1 :=
      Finset.prod_eq_one fun t _ ↦ absurd t.isLt (by omega)
    have h2 : (∏ t : Fin F.intervals.length, (F.starSize t)!) = 1 :=
      Finset.prod_eq_one fun t _ ↦ absurd t.isLt (by omega)
    have hH1 : H = 1 := Finset.prod_eq_one fun t _ ↦ absurd t.isLt (by omega)
    have hK1 : K = 1 := Finset.prod_eq_one fun t _ ↦ absurd t.isLt (by omega)
    have hev1 : LHS = 1 := by
      have h := hev.trans h1
      change LHS * H = 1 at h
      rwa [hH1, mul_one] at h
    have huniv1 : RHS = 1 := by
      have h := huniv.trans h2
      change RHS * K = 1 at h
      rwa [hK1, mul_one] at h
    rw [hev1, huniv1]
  · let last : Fin F.intervals.length := ⟨F.intervals.length - 1, by omega⟩
    have hlast : hm last ≤ (F.starSize last)! := by
      refine (factorial_div_two_mul_ceil_le (a := F.starSize last) (b := 0) (by simp)).trans ?_
      simp
    have ht_ineq (t : Fin (F.intervals.length - 1)) :
        hm ⟨t.val, by omega⟩ * (F.starOverlap t)! ≤ (F.starSize ⟨t.val, by omega⟩)! * hk t :=
      factorial_halves_mul_le (F.starOverlap_le_starSize t)
    have hprod_t := Finset.prod_le_prod
      (s := (Finset.univ : Finset (Fin (F.intervals.length - 1)))) fun t _ ↦ ht_ineq t
    simp only [Finset.prod_mul_distrib] at hprod_t
    let eSplit : Fin (F.intervals.length - 1) ≃ ↑(Finset.univ.erase last) :=
      { toFun := fun t ↦ ⟨⟨t.val, by omega⟩, Finset.mem_erase.mpr
          ⟨Fin.ne_of_lt (by simp [last]), Finset.mem_univ _⟩⟩
        invFun := fun t ↦ ⟨t.1.val, by
          have hlt := t.1.isLt
          have hne : t.1.val ≠ last.val := Fin.val_ne_of_ne (Finset.mem_erase.mp t.2).1
          dsimp [last] at hne; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsplit_hm : (∏ t : Fin F.intervals.length, hm t) =
        hm last * ∏ t : Fin (F.intervals.length - 1), hm ⟨t.val, by omega⟩ := by
      rw [← Finset.mul_prod_erase Finset.univ hm (Finset.mem_univ last),
        ← Finset.prod_coe_sort (Finset.univ.erase last), ← eSplit.prod_comp]
      rfl
    have hsplit_sz : (∏ t : Fin F.intervals.length, (F.starSize t)!) =
        (F.starSize last)! *
          ∏ t : Fin (F.intervals.length - 1), (F.starSize ⟨t.val, by omega⟩)! := by
      rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ (F.starSize t)!) (Finset.mem_univ last),
        ← Finset.prod_coe_sort (Finset.univ.erase last), ← eSplit.prod_comp]
      rfl
    calc LHS * (H * K) = (LHS * H) * K := by ring
      _ = (∏ t, hm t) * K := by rw [hev]
      _ = hm last * ((∏ t : Fin (F.intervals.length - 1), hm ⟨t.val, by omega⟩) * K) := by
          rw [hsplit_hm]; ring
      _ ≤ (F.starSize last)! *
            ((∏ t : Fin (F.intervals.length - 1), (F.starSize ⟨t.val, by omega⟩)!) * H) :=
          Nat.mul_le_mul hlast hprod_t
      _ = (∏ t, (F.starSize t)!) * H := by rw [hsplit_sz]; ring
      _ = (RHS * K) * H := by rw [huniv]
      _ = RHS * (H * K) := by ring

/-- **Theorem 5.1 (`\label{t:main}`, descending star network form)**: for every `F` and `h : ℕ`,
$|\Pi_{J,J}(F)| \cdot |\Pi_{\bar J,\bar J}(F)| \le |\Pi_{[h],[h]}(F)| \cdot
|\Pi_{[h+1,n],[h+1,n]}(F)|$, following the paper's cut vs no-cut case split. -/
theorem DescendingStarNetwork.card_pathFamily_even_odd_le_prefix {n : ℕ}
    (F : DescendingStarNetwork n) (h : ℕ) :
    Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
      Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl) ≤
    Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
      Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) := by
  by_cases hcut : ∃ iv ∈ F.intervals, iv.1.val < h ∧ h ≤ iv.2.val
  · obtain ⟨iv, _, hc, hd⟩ := hcut
    have hh : 1 ≤ h := by omega
    have hhn : h ≤ n := by have := iv.2.isLt; omega
    obtain ⟨q', hq'⟩ := phiMerge_unique_cut hh hhn F
    calc Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
          Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl)
        ≤ Nat.card ((phiMerge h F).PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
            Nat.card ((phiMerge h F).PathFamily (evenOneBasedFinset n)ᶜ
              (evenOneBasedFinset n)ᶜ rfl) :=
          card_pathFamily_mul_compl_le_phiMerge h F (evenOneBasedFinset n)
      _ ≤ Nat.card ((phiMerge h F).PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
            Nat.card ((phiMerge h F).PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) :=
          card_pathFamily_even_odd_le_prefix_of_unique (phiMerge h F) hh hhn q' hq'
      _ = Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
            Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) :=
          (card_pathFamily_prefix_mul_compl_phiMerge h F).symm
  · rw [card_pathFamily_prefix_mul_compl_eq_univ_of_not_contains_cut F hcut]
    exact card_pathFamily_even_odd_le_univ F

/-- **Theorem 5.1 (`\label{t:main}`, antiadjacency matrix form over `ℕ`)**: for `A ∈ \mathcal{A}_n`
and `h : ℕ`, $\mathrm{perm}(A_{J,J})\mathrm{perm}(A_{\bar J,\bar J}) \le
\mathrm{perm}(A_{I,I})\mathrm{perm}(A_{\bar I,\bar I})$. -/
theorem IsAntiAdjUIO.permanent_even_odd_le_prefix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) (h : ℕ) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    (A.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent := by
  rw [permanent_submatrix_eq_card_pathFamily hA (evenOneBasedFinset n),
    permanent_submatrix_eq_card_pathFamily hA (evenOneBasedFinset n)ᶜ,
    permanent_submatrix_eq_card_pathFamily hA (prefixFinset n h),
    permanent_submatrix_eq_card_pathFamily hA (prefixFinset n h)ᶜ]
  exact (antiadjToDSN hA).card_pathFamily_even_odd_le_prefix h

/-- **Theorem 5.1 (`\label{t:main}`, over any ordered commutative semiring `R`)**. -/
theorem IsAntiAdjUIO.permanent_toRing_even_odd_le_prefix {n : ℕ} (R : Type*)
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) (h : ℕ) :
    ((IsAntiAdjUIO.toRing R A).submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      ((IsAntiAdjUIO.toRing R A).submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    ((IsAntiAdjUIO.toRing R A).submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
      ((IsAntiAdjUIO.toRing R A).submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent := by
  simp_rw [permanent_toRing_submatrix_eq]
  exact_mod_cast Nat.mono_cast (hA.permanent_even_odd_le_prefix h)

/-- **Theorem 5.1 (`\label{t:main}`, unit interval order poset form under Algorithm 2.2)**. -/
theorem IsARLabeling.permanent_even_odd_le_prefix {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] {n : ℕ} {e : Fin n ≃ α} (hα : IsUnitIntervalOrder α)
    (he : IsARLabeling e) (h : ℕ) :
    ((posetAntiAdj e).submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      ((posetAntiAdj e).submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    ((posetAntiAdj e).submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
      ((posetAntiAdj e).submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent :=
  (he.isAntiAdjUIO hα).permanent_even_odd_le_prefix h

end MainTheoremOne

/-! ### 3. Theorem 5.2: Even/Odd vs `{i}ᶜ` and `{i}` -/

section MainTheoremTwo

/-- **Theorem 5.2 (`\label{t:maintwo}`, descending star network form)**: for every `i : Fin n`,
$|\Pi_{J,J}(F)| \cdot |\Pi_{\bar J,\bar J}(F)| \le |\Pi_{[n]\setminus\{i\},[n]\setminus\{i\}}(F)|
\cdot |\Pi_{\{i\},\{i\}}(F)|$. -/
theorem DescendingStarNetwork.card_pathFamily_even_odd_le_compl_singleton {n : ℕ}
    (F : DescendingStarNetwork n) (i : Fin n) :
    Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
      Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl) ≤
    Nat.card (F.PathFamily ({i}ᶜ) ({i}ᶜ) rfl) * Nat.card (F.PathFamily {i} {i} rfl) := by
  obtain ⟨p, q, hpq, hrange⟩ := F.exists_unique_range_containing i
  have hev := card_pathFamily_even_odd_mul_prod F
  have hsgl := card_pathFamily_compl_singleton_mul_prod F i hpq hrange
  set LHS := Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
    Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl)
  set RHS := Nat.card (F.PathFamily ({i}ᶜ) ({i}ᶜ) rfl) * Nat.card (F.PathFamily {i} {i} rfl)
  let hm (t : Fin F.intervals.length) := (F.starSize t / 2)! * ((F.starSize t + 1) / 2)!
  let hk (t : Fin (F.intervals.length - 1)) :=
    (F.starOverlap t / 2)! * ((F.starOverlap t + 1) / 2)!
  let sz' (t : Fin F.intervals.length) :=
    if p ≤ t ∧ t ≤ q then F.starSize t - 1 else F.starSize t
  let ov' (t : Fin (F.intervals.length - 1)) :=
    if p.val ≤ t.val ∧ t.val < q.val then F.starOverlap t - 1 else F.starOverlap t
  let K' := ∏ t : Fin (F.intervals.length - 1), (ov' t)!
  let H := ∏ t : Fin (F.intervals.length - 1), hk t
  have hK'_pos : 0 < K' := Finset.prod_pos fun t _ ↦ Nat.factorial_pos _
  have hH_pos : 0 < H := Finset.prod_pos fun t _ ↦
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  suffices hmul : LHS * (H * K') ≤ RHS * (H * K') from
    Nat.le_of_mul_le_mul_right hmul (mul_pos hH_pos hK'_pos)
  let eIdx : Fin (F.intervals.length - 1) ≃ { t : Fin F.intervals.length // t ≠ q } :=
    { toFun := fun t ↦ if hlt : t.val < q.val then ⟨⟨t.val, by omega⟩, Fin.ne_of_lt hlt⟩
        else ⟨⟨t.val + 1, by omega⟩, by
          intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
      invFun := fun t ↦ if hlt : t.1.val < q.val then ⟨t.1.val, by omega⟩
        else ⟨t.1.val - 1, by
          have hlt_t := t.1.isLt; have hlt_q := q.isLt
          have hne : t.1.val ≠ q.val := Fin.val_ne_of_ne t.2
          omega⟩
      left_inv := fun t ↦ Fin.ext <| by
        dsimp only
        by_cases hlt : t.val < q.val
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte]
          have hge : ¬ t.val + 1 < q.val := by omega
          simp [hge]
      right_inv := fun t ↦ Subtype.ext <| Fin.ext <| by
        dsimp only
        have hne : t.1.val ≠ q.val := Fin.val_ne_of_ne t.2
        by_cases hlt : t.1.val < q.val
        · simp [hlt]
        · have h1 : ¬ t.1.val - 1 < q.val := by omega
          simp [hlt, h1]; omega }
  let eErase : Fin (F.intervals.length - 1) ≃ ↑(Finset.univ.erase q) :=
    eIdx.trans ⟨fun t ↦ ⟨t.1, Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩⟩,
      fun t ↦ ⟨t.1, (Finset.mem_erase.mp t.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsplit_hm : (∏ t : Fin F.intervals.length, hm t) =
      hm q * ∏ t : Fin (F.intervals.length - 1), hm (eIdx t).1 := by
    rw [← Finset.mul_prod_erase Finset.univ hm (Finset.mem_univ q),
      ← Finset.prod_coe_sort (Finset.univ.erase q), ← eErase.prod_comp]
    rfl
  have hsplit_sz' : (∏ t : Fin F.intervals.length, (sz' t)!) =
      (sz' q)! * ∏ t : Fin (F.intervals.length - 1), (sz' (eIdx t).1)! := by
    rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ (sz' t)!) (Finset.mem_univ q),
      ← Finset.prod_coe_sort (Finset.univ.erase q), ← eErase.prod_comp]
    rfl
  have hq_mem : (F.intervals[q.val]).1 ≤ i ∧ i ≤ (F.intervals[q.val]).2 :=
    (hrange q).mpr ⟨hpq, le_rfl⟩
  have hq_pos : 1 ≤ F.starSize q := by
    have := hq_mem.1.trans hq_mem.2
    rw [← F.intervalCardOn_univ_eq_starSize q,
      intervalCardOn_univ (F.fst_le_snd_getElem q.val q.isLt)]
    exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Fin.le_def.mp this))
  have hq_ineq : hm q ≤ (sz' q)! := by
    have hsq : sz' q = F.starSize q - 1 := by simp [sz', hpq]
    rw [hsq]
    refine (factorial_div_two_mul_ceil_le (a := F.starSize q - 1) (b := 1)
      (by omega)).trans ?_
    simp
  have ht_ineq (t : Fin (F.intervals.length - 1)) :
      hm (eIdx t).1 * (ov' t)! ≤ (sz' (eIdx t).1)! * hk t := by
    by_cases hltq : t.val < q.val
    · have heq : (eIdx t).1 = ⟨t.val, by omega⟩ := by simp [eIdx, hltq]
      rw [heq]
      by_cases hgep : p.val ≤ t.val
      · have hsz : sz' ⟨t.val, by omega⟩ = F.starSize ⟨t.val, by omega⟩ - 1 := by
          simp only [sz', Fin.le_def, hgep, hltq.le, and_self, ↓reduceIte]
        have hov : ov' t = F.starOverlap t - 1 := by simp [ov', hgep, hltq]
        have ht0 := (hrange ⟨t.val, by omega⟩).mpr
          ⟨Fin.le_def.mpr hgep, Fin.le_def.mpr hltq.le⟩
        have ht1 := (hrange ⟨t.val + 1, by omega⟩).mpr
          ⟨Fin.le_def.mpr (by dsimp only; omega), Fin.le_def.mpr (by dsimp only; omega)⟩
        have hov_pos : 1 ≤ F.starOverlap t := by
          have h12 : (F.intervals[t.val]'(by omega)).1 ≤
              (F.intervals[t.val + 1]'(by omega)).2 :=
            ht0.1.trans ht1.2
          rw [← F.intervalCardOn_univ_eq_starOverlap t, intervalCardOn_univ h12]
          exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Fin.le_def.mp h12))
        rw [hsz, hov]
        exact factorial_halves_mul_pred_le hov_pos (F.starOverlap_le_starSize t)
      · have hsz : sz' ⟨t.val, by omega⟩ = F.starSize ⟨t.val, by omega⟩ := by
          simp only [sz', Fin.le_def, show ¬ (p.val ≤ t.val ∧ t.val ≤ q.val) by omega,
            ↓reduceIte]
        have hov : ov' t = F.starOverlap t := by simp [ov', hgep]
        rw [hsz, hov]
        exact factorial_halves_mul_le (F.starOverlap_le_starSize t)
    · have heq : (eIdx t).1 = ⟨t.val + 1, by omega⟩ := by simp [eIdx, hltq]
      have hnot_q : ¬ (p.val ≤ t.val ∧ t.val < q.val) := by omega
      have hnot_q' : ¬ (p ≤ (⟨t.val + 1, by omega⟩ : Fin F.intervals.length) ∧
          (⟨t.val + 1, by omega⟩ : Fin F.intervals.length) ≤ q) := by
        simp only [Fin.le_def]; omega
      rw [heq]
      have hsz : sz' ⟨t.val + 1, by omega⟩ = F.starSize ⟨t.val + 1, by omega⟩ := by
        simp [sz', hnot_q']
      have hov : ov' t = F.starOverlap t := by simp [ov', hnot_q]
      rw [hsz, hov]
      exact factorial_halves_mul_le (F.starOverlap_le_starSize_succ t)
  have hprod_t := Finset.prod_le_prod
    (s := (Finset.univ : Finset (Fin (F.intervals.length - 1)))) fun t _ ↦ ht_ineq t
  simp only [Finset.prod_mul_distrib] at hprod_t
  calc LHS * (H * K') = (LHS * H) * K' := by ring
    _ = (∏ t, hm t) * K' := by rw [hev]
    _ = hm q * ((∏ t, hm (eIdx t).1) * K') := by rw [hsplit_hm]; ring
    _ ≤ (sz' q)! * ((∏ t, (sz' (eIdx t).1)!) * H) := Nat.mul_le_mul hq_ineq hprod_t
    _ = (∏ t, (sz' t)!) * H := by rw [hsplit_sz']; ring
    _ = (RHS * K') * H := by rw [hsgl]
    _ = RHS * (H * K') := by ring

/-- **Theorem 5.2 (`\label{t:maintwo}`, antiadjacency matrix form over `ℕ`)**. -/
theorem IsAntiAdjUIO.permanent_even_odd_le_compl_singleton {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) (i : Fin n) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    (A.submatrix (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)
        (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)).permanent *
      (A.submatrix (({i} : Finset (Fin n)).orderEmbOfFin rfl)
        (({i} : Finset (Fin n)).orderEmbOfFin rfl)).permanent := by
  rw [permanent_submatrix_eq_card_pathFamily hA (evenOneBasedFinset n),
    permanent_submatrix_eq_card_pathFamily hA (evenOneBasedFinset n)ᶜ,
    permanent_submatrix_eq_card_pathFamily hA {i}ᶜ,
    permanent_submatrix_eq_card_pathFamily hA {i}]
  exact (antiadjToDSN hA).card_pathFamily_even_odd_le_compl_singleton i

/-- **Theorem 5.2 (`\label{t:maintwo}`, over any ordered commutative semiring `R`)**. -/
theorem IsAntiAdjUIO.permanent_toRing_even_odd_le_compl_singleton {n : ℕ} (R : Type*)
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) (i : Fin n) :
    ((IsAntiAdjUIO.toRing R A).submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      ((IsAntiAdjUIO.toRing R A).submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    ((IsAntiAdjUIO.toRing R A).submatrix (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)
        (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)).permanent *
      ((IsAntiAdjUIO.toRing R A).submatrix (({i} : Finset (Fin n)).orderEmbOfFin rfl)
        (({i} : Finset (Fin n)).orderEmbOfFin rfl)).permanent := by
  simp_rw [permanent_toRing_submatrix_eq]
  exact_mod_cast Nat.mono_cast (hA.permanent_even_odd_le_compl_singleton i)

/-- **Theorem 5.2 (`\label{t:maintwo}`, unit interval order poset form under Algorithm 2.2)**. -/
theorem IsARLabeling.permanent_even_odd_le_compl_singleton {α : Type*} [Fintype α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] {n : ℕ} {e : Fin n ≃ α}
    (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) (i : Fin n) :
    ((posetAntiAdj e).submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      ((posetAntiAdj e).submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    ((posetAntiAdj e).submatrix (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)
        (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)).permanent *
      ((posetAntiAdj e).submatrix (({i} : Finset (Fin n)).orderEmbOfFin rfl)
        (({i} : Finset (Fin n)).orderEmbOfFin rfl)).permanent :=
  (he.isAntiAdjUIO hα).permanent_even_odd_le_compl_singleton i

end MainTheoremTwo

/-! ### 4. Counterexample `M(k)` showing Theorem 5.2 fails for general TNN matrices -/

section CounterexampleM

/-- The `4 × 4` weighted planar-network path matrix `M(k)` (`main.tex:3031-3052`):
`[[1, 1, 1, 0], [1, 1 + k, 1 + k, k], [1, 1 + k, 1 + k, k], [0, 1, 1, 1]]`. -/
@[expose] def counterexampleM (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 0;
     1, 1 + k, 1 + k, k;
     1, 1 + k, 1 + k, k;
     0, 1, 1, 1]

theorem counterexampleM_def (k : ℝ) :
    counterexampleM k =
      !![1, 1, 1, 0;
         1, 1 + k, 1 + k, k;
         1, 1 + k, 1 + k, k;
         0, 1, 1, 1] := rfl

private def cmU : Fin 4 → ℝ := ![1, 1, 1, 0]
private def cmV : Fin 4 → ℝ := ![1, 1, 1, 0]
private def cmW (k : ℝ) : Fin 4 → ℝ := ![0, k, k, 1]
private def cmZ : Fin 4 → ℝ := ![0, 1, 1, 1]

private lemma counterexampleM_eq_rankTwo (k : ℝ) (i j : Fin 4) :
    counterexampleM k i j = cmU i * cmV j + cmW k i * cmZ j := by
  fin_cases i <;> fin_cases j <;> simp [counterexampleM, cmU, cmV, cmW, cmZ]

private lemma counterexampleM_row_one_eq_two (k : ℝ) :
    counterexampleM k 1 = counterexampleM k 2 := by
  ext j; fin_cases j <;> simp [counterexampleM]

private lemma counterexampleM_row_comb (k : ℝ) (r : Fin 4) (hr : r = 1 ∨ r = 2) (j : Fin 4) :
    counterexampleM k r j = counterexampleM k 0 j + k * counterexampleM k 3 j := by
  rcases hr with rfl | rfl <;> fin_cases j <;> simp [counterexampleM]

/-- For every `k ≥ 0`, the `4 × 4` matrix `counterexampleM k` is totally nonnegative. -/
theorem isTotallyNonneg_counterexampleM {k : ℝ} (hk : 0 ≤ k) :
    (counterexampleM k).IsTotallyNonneg := by
  intro m rows cols hrows hcols
  have hm : m ≤ 4 := by
    simpa using Fintype.card_le_of_injective rows hrows.injective
  interval_cases m
  · simp
  · have h1 : ((counterexampleM k).submatrix rows cols).det =
        counterexampleM k (rows 0) (cols 0) := by
      simp [Matrix.det_unique]
    rw [h1]
    generalize rows 0 = r0
    generalize cols 0 = c0
    fin_cases r0 <;> fin_cases c0 <;> simp [counterexampleM] <;> linarith
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, counterexampleM_eq_rankTwo]
    have hfact :
        (cmU (rows 0) * cmV (cols 0) + cmW k (rows 0) * cmZ (cols 0)) *
          (cmU (rows 1) * cmV (cols 1) + cmW k (rows 1) * cmZ (cols 1)) -
        (cmU (rows 0) * cmV (cols 1) + cmW k (rows 0) * cmZ (cols 1)) *
          (cmU (rows 1) * cmV (cols 0) + cmW k (rows 1) * cmZ (cols 0)) =
        (cmU (rows 0) * cmW k (rows 1) - cmU (rows 1) * cmW k (rows 0)) *
          (cmV (cols 0) * cmZ (cols 1) - cmV (cols 1) * cmZ (cols 0)) := by ring
    rw [hfact]
    have hr01 : rows 0 < rows 1 := hrows (by decide : (0 : Fin 2) < 1)
    have hc01 : cols 0 < cols 1 := hcols (by decide : (0 : Fin 2) < 1)
    refine mul_nonneg ?_ ?_
    · generalize h0 : rows 0 = r0 at hr01 ⊢
      generalize h1 : rows 1 = r1 at hr01 ⊢
      fin_cases r0 <;> fin_cases r1
      all_goals first
        | exact absurd hr01 (by decide)
        | (simp [cmU, cmW]; done)
        | (simp [cmU, cmW]; linarith)
    · generalize h0 : cols 0 = c0 at hc01 ⊢
      generalize h1 : cols 1 = c1 at hc01 ⊢
      fin_cases c0 <;> fin_cases c1
      all_goals first | exact absurd hc01 (by decide) | simp [cmV, cmZ]
  · suffices h0 : ((counterexampleM k).submatrix rows cols).det = 0 from h0.ge
    have hr01 : (rows 0).val < (rows 1).val := hrows (by decide : (0 : Fin 3) < 1)
    have hr12 : (rows 1).val < (rows 2).val := hrows (by decide : (1 : Fin 3) < 2)
    have hr2_lt : (rows 2).val < 4 := (rows 2).isLt
    by_cases h0 : (rows 0).val = 0
    · by_cases h1 : (rows 1).val = 1
      · by_cases h2 : (rows 2).val = 2
        · have hr1 : rows 1 = 1 := Fin.ext h1
          have hr2 : rows 2 = 2 := Fin.ext h2
          exact Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2) <|
            funext fun j ↦ by
              simp [Matrix.submatrix_apply, hr1, hr2, counterexampleM_row_one_eq_two]
        · have hr0 : rows 0 = 0 := Fin.ext h0
          have hr1 : rows 1 = 1 := Fin.ext h1
          have hr2 : rows 2 = 3 := Fin.ext (by omega)
          rw [Matrix.det_fin_three]
          simp only [Matrix.submatrix_apply, hr0, hr1, hr2,
            counterexampleM_row_comb k 1 (Or.inl rfl)]
          ring
      · have hr0 : rows 0 = 0 := Fin.ext h0
        have hr1 : rows 1 = 2 := Fin.ext (by omega)
        have hr2 : rows 2 = 3 := Fin.ext (by omega)
        rw [Matrix.det_fin_three]
        simp only [Matrix.submatrix_apply, hr0, hr1, hr2,
          counterexampleM_row_comb k 2 (Or.inr rfl)]
        ring
    · have hr0 : rows 0 = 1 := Fin.ext (by omega)
      have hr1 : rows 1 = 2 := Fin.ext (by omega)
      exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1) <|
        funext fun j ↦ by
          simp [Matrix.submatrix_apply, hr0, hr1, counterexampleM_row_one_eq_two]
  · suffices h0 : ((counterexampleM k).submatrix rows cols).det = 0 from h0.ge
    have hr1 : rows 1 = 1 := by
      have h01 := hrows (by decide : (0 : Fin 4) < 1)
      have h12 := hrows (by decide : (1 : Fin 4) < 2)
      have h23 := hrows (by decide : (2 : Fin 4) < 3)
      omega
    have hr2 : rows 2 = 2 := by
      have h01 := hrows (by decide : (0 : Fin 4) < 1)
      have h12 := hrows (by decide : (1 : Fin 4) < 2)
      have h23 := hrows (by decide : (2 : Fin 4) < 3)
      omega
    exact Matrix.det_zero_of_row_eq (by decide : (1 : Fin 4) ≠ 2) <|
      funext fun j ↦ by
        simp [Matrix.submatrix_apply, hr1, hr2, counterexampleM_row_one_eq_two]

private lemma permanent_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]

private lemma perm3_prod (A : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3))
    (a b c : Fin 3) (h0 : σ 0 = a) (h1 : σ 1 = b) (h2 : σ 2 = c) :
    (∏ i : Fin 3, A (σ i) i) = A a 0 * A b 1 * A c 2 := by
  rw [Fin.prod_univ_three, h0, h1, h2]

private lemma permanent_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.permanent =
      A 0 0 * A 1 1 * A 2 2 + A 1 0 * A 0 1 * A 2 2 +
      A 2 0 * A 1 1 * A 0 2 + A 0 0 * A 2 1 * A 1 2 +
      A 1 0 * A 2 1 * A 0 2 + A 2 0 * A 0 1 * A 1 2 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [perm3_prod A 1 0 1 2 rfl rfl rfl,
    perm3_prod A (Equiv.swap 0 1) 1 0 2 (by decide) (by decide) (by decide),
    perm3_prod A (Equiv.swap 0 2) 2 1 0 (by decide) (by decide) (by decide),
    perm3_prod A (Equiv.swap 1 2) 0 2 1 (by decide) (by decide) (by decide),
    perm3_prod A (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 0 (by decide) (by decide) (by decide),
    perm3_prod A (Equiv.swap 1 2 * Equiv.swap 0 1) 2 0 1 (by decide) (by decide) (by decide)]
  ring

/-- Exact permanent difference (`main.tex:3053-3056`): for `M(k)` with `i = 3` (0-based `2`),
`perm(M_{124,124}) * perm(M_{3,3}) - perm(M_{13,13}) * perm(M_{24,24}) = -k`. -/
theorem counterexampleM_perm_diff (k : ℝ) :
    ((counterexampleM k).submatrix (({2}ᶜ : Finset (Fin 4)).orderEmbOfFin rfl)
        (({2}ᶜ : Finset (Fin 4)).orderEmbOfFin rfl)).permanent *
      ((counterexampleM k).submatrix (({2} : Finset (Fin 4)).orderEmbOfFin rfl)
        (({2} : Finset (Fin 4)).orderEmbOfFin rfl)).permanent -
    ((counterexampleM k).submatrix ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl)).permanent *
      ((counterexampleM k).submatrix ((evenOneBasedFinset 4).orderEmbOfFin rfl)
        ((evenOneBasedFinset 4).orderEmbOfFin rfl)).permanent = -k := by
  have hcard124 : ({2}ᶜ : Finset (Fin 4)).card = 3 := by decide
  have hcard3 : ({2} : Finset (Fin 4)).card = 1 := by decide
  have hev4 : evenOneBasedFinset 4 = {1, 3} := by
    ext x; fin_cases x <;> simp [mem_evenOneBasedFinset]
  have hodd4 : (evenOneBasedFinset 4)ᶜ = {0, 2} := by
    ext x; fin_cases x <;> simp [hev4]
  have hcard13 : (evenOneBasedFinset 4)ᶜ.card = 2 := by rw [hodd4]; decide
  have hcard24 : (evenOneBasedFinset 4).card = 2 := by rw [hev4]; decide
  have hS124 : ∀ x : Fin 3,
      (({2}ᶜ : Finset (Fin 4)).orderEmbOfFin rfl) (Fin.cast hcard124.symm x) =
        ![0, 1, 3] x := by
    let f : Fin 3 → Fin 4 :=
      fun x ↦ (({2}ᶜ : Finset (Fin 4)).orderEmbOfFin rfl) (Fin.cast hcard124.symm x)
    have hf_mono : StrictMono f := fun a b hab ↦
      (({2}ᶜ : Finset (Fin 4)).orderEmbOfFin rfl).strictMono hab
    have hf_mem : ∀ x : Fin 3, f x ≠ 2 := fun x ↦ by
      have hm := Finset.orderEmbOfFin_mem ({2}ᶜ : Finset (Fin 4)) rfl (Fin.cast hcard124.symm x)
      exact Finset.mem_singleton.not.mp (Finset.mem_compl.mp hm)
    have h01 : (f 0).val < (f 1).val := hf_mono (by decide : (0 : Fin 3) < 1)
    have h12 : (f 1).val < (f 2).val := hf_mono (by decide : (1 : Fin 3) < 2)
    have hn0 : (f 0).val ≠ 2 := Fin.val_ne_of_ne (hf_mem 0)
    have hn1 : (f 1).val ≠ 2 := Fin.val_ne_of_ne (hf_mem 1)
    have hn2 : (f 2).val ≠ 2 := Fin.val_ne_of_ne (hf_mem 2)
    have hlt2 : (f 2).val < 4 := (f 2).isLt
    intro x; fin_cases x
    · exact Fin.ext (by change (f 0).val = 0; omega)
    · exact Fin.ext (by change (f 1).val = 1; omega)
    · exact Fin.ext (by change (f 2).val = 3; omega)
  have hS3 : ∀ x : Fin 1,
      (({2} : Finset (Fin 4)).orderEmbOfFin rfl) (Fin.cast hcard3.symm x) =
        ![2] x := fun x ↦ by
    fin_cases x
    have hm := Finset.orderEmbOfFin_mem ({2} : Finset (Fin 4)) rfl (Fin.cast hcard3.symm 0)
    exact Finset.mem_singleton.mp hm
  have hS13 : ∀ x : Fin 2,
      ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl) (Fin.cast hcard13.symm x) =
        ![0, 2] x := by
    let f : Fin 2 → Fin 4 :=
      fun x ↦ ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl) (Fin.cast hcard13.symm x)
    have hf_mono : StrictMono f := fun a b hab ↦
      ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl).strictMono hab
    have hf_mem : ∀ x : Fin 2, (f x).val = 0 ∨ (f x).val = 2 := fun x ↦ by
      have hm := Finset.orderEmbOfFin_mem (evenOneBasedFinset 4)ᶜ rfl (Fin.cast hcard13.symm x)
      have hlt : (f x).val < 4 := (f x).isLt
      simp only [Finset.mem_compl, mem_evenOneBasedFinset] at hm
      change (f x).val % 2 ≠ 1 at hm
      omega
    have h01 : (f 0).val < (f 1).val := hf_mono (by decide : (0 : Fin 2) < 1)
    rcases hf_mem 0 with h0 | h0 <;> rcases hf_mem 1 with h1 | h1
    · omega
    · intro x; fin_cases x
      · exact Fin.ext h0
      · exact Fin.ext h1
    · omega
    · omega
  have hS24 : ∀ x : Fin 2,
      ((evenOneBasedFinset 4).orderEmbOfFin rfl) (Fin.cast hcard24.symm x) =
        ![1, 3] x := by
    let f : Fin 2 → Fin 4 :=
      fun x ↦ ((evenOneBasedFinset 4).orderEmbOfFin rfl) (Fin.cast hcard24.symm x)
    have hf_mono : StrictMono f := fun a b hab ↦
      ((evenOneBasedFinset 4).orderEmbOfFin rfl).strictMono hab
    have hf_mem : ∀ x : Fin 2, (f x).val = 1 ∨ (f x).val = 3 := fun x ↦ by
      have hm := Finset.orderEmbOfFin_mem (evenOneBasedFinset 4) rfl (Fin.cast hcard24.symm x)
      have hlt : (f x).val < 4 := (f x).isLt
      rw [mem_evenOneBasedFinset] at hm
      change (f x).val % 2 = 1 at hm
      omega
    have h01 : (f 0).val < (f 1).val := hf_mono (by decide : (0 : Fin 2) < 1)
    rcases hf_mem 0 with h0 | h0 <;> rcases hf_mem 1 with h1 | h1
    · omega
    · intro x; fin_cases x
      · exact Fin.ext h0
      · exact Fin.ext h1
    · omega
    · omega
  rw [permanent_submatrix_cast _ _ hcard124 hS124,
    permanent_submatrix_cast _ _ hcard3 hS3,
    permanent_submatrix_cast _ _ hcard13 hS13,
    permanent_submatrix_cast _ _ hcard24 hS24]
  rw [permanent_fin_three, Matrix.permanent_unique, permanent_fin_two, permanent_fin_two]
  simp [counterexampleM]; ring

/-- For any `k > 0`, `counterexampleM k` is totally nonnegative yet violates the inequality of
Theorem 5.2 at `i = 2` (1-based `3`). -/
theorem counterexampleM_refutes_compl_singleton {k : ℝ} (hk : 0 < k) :
    (counterexampleM k).IsTotallyNonneg ∧
      ((counterexampleM k).submatrix (({2}ᶜ : Finset (Fin 4)).orderEmbOfFin rfl)
          (({2}ᶜ : Finset (Fin 4)).orderEmbOfFin rfl)).permanent *
        ((counterexampleM k).submatrix (({2} : Finset (Fin 4)).orderEmbOfFin rfl)
          (({2} : Finset (Fin 4)).orderEmbOfFin rfl)).permanent <
      ((counterexampleM k).submatrix ((evenOneBasedFinset 4).orderEmbOfFin rfl)
          ((evenOneBasedFinset 4).orderEmbOfFin rfl)).permanent *
        ((counterexampleM k).submatrix ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl)
          ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl)).permanent := by
  refine ⟨isTotallyNonneg_counterexampleM hk.le, ?_⟩
  have hdiff := counterexampleM_perm_diff k
  linarith

end CounterexampleM

/-! ### 5. Section 6 (part 2): Modulo-`s` Counting, `n = 13` Example, and Theorem 6.4 -/

section ModuloSChains

/-- Residue-class subset $[1, n]_r^s = \{i \in [n] \mid i \equiv r \pmod{s}\}$ in 0-based
`Fin n` indexing (1-based value `i.val + 1`). -/
@[expose] def residueFinset (n r s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i.val + 1) % s = r % s

theorem residueFinset_def (n r s : ℕ) :
    residueFinset n r s = Finset.univ.filter fun i : Fin n ↦ (i.val + 1) % s = r % s := rfl

@[simp, grind =]
theorem mem_residueFinset {n r s : ℕ} {i : Fin n} :
    i ∈ residueFinset n r s ↔ (i.val + 1) % s = r % s := by
  simp [residueFinset]

@[simp]
theorem residueFinset_zero_two (n : ℕ) : residueFinset n 0 2 = evenOneBasedFinset n := by
  ext i; simp only [mem_residueFinset, mem_evenOneBasedFinset]; omega

@[simp]
theorem residueFinset_one_two (n : ℕ) : residueFinset n 1 2 = (evenOneBasedFinset n)ᶜ := by
  ext i; simp only [mem_residueFinset, Finset.mem_compl, mem_evenOneBasedFinset]; omega

@[simp]
theorem residueFinset_zero_one (n : ℕ) : residueFinset n 0 1 = Finset.univ := by
  ext i; simp [mem_residueFinset, Nat.mod_one]

private lemma intervalCardOn_residueFinset_eq {n : ℕ} (r s : ℕ) (iv : Fin n × Fin n) :
    intervalCardOn (residueFinset n r s) iv =
      (residueInterval (iv.1.val + 1) (iv.2.val + 1) r s).card :=
  intervalCardOn_residueFinset r s iv.1 iv.2

/-- **Lemma 6.3 (`\label{eq:counting r mod s}`, product form)**: for `F : DescendingStarNetwork n`
and any `r, s : ℕ`, multiplying $|\Pi_{[1,n]_r^s, [1,n]_r^s}(F)|$ by the overlap factorials
$\prod_t |[c_t, d_{t+1}]_r^s|!$ yields $\prod_t |[c_t, d_t]_r^s|!$. -/
theorem card_pathFamily_residueFinset_mul_prod {n : ℕ} (F : DescendingStarNetwork n)
    (r s : ℕ) :
    Nat.card (F.PathFamily (residueFinset n r s) (residueFinset n r s) rfl) *
      (∏ t : Fin (F.intervals.length - 1),
        (residueInterval ((F.intervals[t.val]'(by omega)).1.val + 1)
          ((F.intervals[t.val + 1]'(by omega)).2.val + 1) r s).card !) =
    ∏ t : Fin F.intervals.length,
      (residueInterval ((F.intervals[t.val]).1.val + 1)
        ((F.intervals[t.val]).2.val + 1) r s).card ! := by
  have h := F.permanent_submatrix_mul_prod (residueFinset n r s)
  rw [F.permanent_pathMatrix_submatrix (residueFinset n r s) (residueFinset n r s) rfl] at h
  simp_rw [intervalCardOn_residueFinset_eq] at h
  exact h

/-- **Lemma 6.3 (`\label{eq:counting r mod s}`, `\ref{eq:evenoddfractiongen}`,
fractional form)**. -/
theorem card_pathFamily_residueFinset_eq_div {n : ℕ} (F : DescendingStarNetwork n) (r s : ℕ) :
    (Nat.card (F.PathFamily (residueFinset n r s) (residueFinset n r s) rfl) : ℝ) =
      (∏ t : Fin F.intervals.length,
          (((residueInterval ((F.intervals[t.val]).1.val + 1)
            ((F.intervals[t.val]).2.val + 1) r s).card ! : ℕ) : ℝ)) /
        (∏ t : Fin (F.intervals.length - 1),
          (((residueInterval ((F.intervals[t.val]'(by omega)).1.val + 1)
            ((F.intervals[t.val + 1]'(by omega)).2.val + 1) r s).card ! : ℕ) : ℝ)) := by
  have hpos : (∏ t : Fin (F.intervals.length - 1),
      (((residueInterval ((F.intervals[t.val]'(by omega)).1.val + 1)
        ((F.intervals[t.val + 1]'(by omega)).2.val + 1) r s).card ! : ℕ) : ℝ)) ≠ 0 :=
    (prod_pos fun t _ ↦ by positivity).ne'
  rw [eq_div_iff hpos]
  exact_mod_cast card_pathFamily_residueFinset_mul_prod F r s

/-- Worked example (`main.tex:3142-3211`): for
$F = F_{[9,13]} \bullet F_{[5,11]} \bullet F_{[3,6]} \bullet F_{[1,3]} \in \mathcal{D}_{13}$
and $I = \{1, 4, 7, 10, 13\} = [1, 13]_1^3$, we have
$|\Pi_{I, I}(F)| = \frac{2!2!1!1!}{1!0!0!} = 4$. -/
theorem example_residueFinset_thirteen :
    let F : DescendingStarNetwork 13 :=
      { intervals := [(8, 12), (4, 10), (2, 5), (0, 2)]
        fst_le_snd := by
          intro iv hiv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
          rcases hiv with rfl | rfl | rfl | rfl <;> decide
        fst_anti := by decide
        snd_anti := by decide
        covering := by decide }
    residueFinset 13 1 3 = {0, 3, 6, 9, 12} ∧
      Nat.card (F.PathFamily (residueFinset 13 1 3) (residueFinset 13 1 3) rfl) = 4 := by
  intro F
  refine ⟨by ext i; fin_cases i <;> simp [mem_residueFinset], ?_⟩
  have h := card_pathFamily_residueFinset_mul_prod F 1 3
  have hov : (∏ t : Fin (F.intervals.length - 1),
      (residueInterval ((F.intervals[t.val]'(by omega)).1.val + 1)
        ((F.intervals[t.val + 1]'(by omega)).2.val + 1) 1 3).card !) = 1 := by
    change (∏ t : Fin 3, _) = 1
    rw [Fin.prod_univ_three]
    decide
  have hsz : (∏ t : Fin F.intervals.length,
      (residueInterval ((F.intervals[t.val]).1.val + 1)
        ((F.intervals[t.val]).2.val + 1) 1 3).card !) = 4 := by
    change (∏ t : Fin 4, _) = 4
    rw [Fin.prod_univ_four]
    decide
  rw [hov, hsz, mul_one] at h
  exact h

private lemma sum_residueInterval_eq_starSize {n s : ℕ} (hs : 0 < s)
    (F : DescendingStarNetwork n) (t : Fin F.intervals.length) :
    ∑ r : Fin s, (residueInterval ((F.intervals[t.val]).1.val + 1)
      ((F.intervals[t.val]).2.val + 1) r.val s).card = F.starSize t := by
  rw [sum_card_residueInterval hs, Nat.card_Icc,
    ← F.intervalCardOn_univ_eq_starSize t,
    intervalCardOn_univ (F.fst_le_snd_getElem t.val t.isLt)]
  omega

private lemma sum_residueInterval_eq_starOverlap {n s : ℕ} (hs : 0 < s)
    (F : DescendingStarNetwork n) (t : Fin (F.intervals.length - 1)) :
    ∑ r : Fin s, (residueInterval ((F.intervals[t.val]'(by omega)).1.val + 1)
      ((F.intervals[t.val + 1]'(by omega)).2.val + 1) r.val s).card = F.starOverlap t := by
  rw [sum_card_residueInterval hs, Nat.card_Icc, ← F.intervalCardOn_univ_eq_starOverlap t]
  rcases le_or_gt (F.intervals[t.val]'(by omega)).1
      (F.intervals[t.val + 1]'(by omega)).2 with hle | hlt
  · rw [intervalCardOn_univ hle]
    omega
  · rw [intervalCardOn_univ_lt hlt]
    have hlt' : (F.intervals[t.val + 1]'(by omega)).2.val <
        (F.intervals[t.val]'(by omega)).1.val := Fin.lt_def.mp hlt
    omega

/-- **Theorem 6.4 (`\label{t:rmodsmain}`, descending star network form)**: for every `s ≥ 1` and
every `F : DescendingStarNetwork n`,
$\prod_{r=0}^{s} |\Pi_{[1,n]_r^{s+1}, [1,n]_r^{s+1}}(F)| \le
\prod_{r=0}^{s-1} |\Pi_{[1,n]_r^s, [1,n]_r^s}(F)|$. -/
theorem DescendingStarNetwork.prod_card_pathFamily_residueFinset_anti_succ {n : ℕ}
    (F : DescendingStarNetwork n) {s : ℕ} (hs : 0 < s) :
    ∏ r : Fin (s + 1), Nat.card (F.PathFamily (residueFinset n r.val (s + 1))
        (residueFinset n r.val (s + 1)) rfl) ≤
      ∏ r : Fin s, Nat.card (F.PathFamily (residueFinset n r.val s)
        (residueFinset n r.val s) rfl) := by
  rcases Nat.eq_zero_or_pos F.intervals.length with hlen | hlen
  · have hone (m : ℕ) (r : ℕ) :
        Nat.card (F.PathFamily (residueFinset n r m) (residueFinset n r m) rfl) = 1 := by
      have h := card_pathFamily_residueFinset_mul_prod F r m
      have h1 : (∏ t : Fin (F.intervals.length - 1),
          (residueInterval ((F.intervals[t.val]'(by omega)).1.val + 1)
            ((F.intervals[t.val + 1]'(by omega)).2.val + 1) r m).card !) = 1 :=
        Finset.prod_eq_one fun t _ ↦ absurd t.isLt (by omega)
      have h2 : (∏ t : Fin F.intervals.length,
          (residueInterval ((F.intervals[t.val]).1.val + 1)
            ((F.intervals[t.val]).2.val + 1) r m).card !) = 1 :=
        Finset.prod_eq_one fun t _ ↦ absurd t.isLt (by omega)
      rw [h1, h2, mul_one] at h; exact h
    simp [hone]
  · let P (m : ℕ) := ∏ r : Fin m, Nat.card (F.PathFamily (residueFinset n r.val m)
      (residueFinset n r.val m) rfl)
    let ov (t : Fin (F.intervals.length - 1)) (m : ℕ) (r : Fin m) : ℕ :=
      (residueInterval ((F.intervals[t.val]'(by omega)).1.val + 1)
        ((F.intervals[t.val + 1]'(by omega)).2.val + 1) r.val m).card
    let sz (t : Fin F.intervals.length) (m : ℕ) (r : Fin m) : ℕ :=
      (residueInterval ((F.intervals[t.val]).1.val + 1)
        ((F.intervals[t.val]).2.val + 1) r.val m).card
    let K (m : ℕ) := ∏ t : Fin (F.intervals.length - 1), ∏ r : Fin m, (ov t m r)!
    let M (m : ℕ) := ∏ t : Fin F.intervals.length, ∏ r : Fin m, (sz t m r)!
    have hPM (m : ℕ) : P m * K m = M m := by
      calc P m * K m
          = (∏ r : Fin m, Nat.card (F.PathFamily (residueFinset n r.val m)
              (residueFinset n r.val m) rfl)) *
            (∏ r : Fin m, ∏ t : Fin (F.intervals.length - 1), (ov t m r)!) := by
            congr 1; exact Finset.prod_comm
        _ = ∏ r : Fin m, (Nat.card (F.PathFamily (residueFinset n r.val m)
              (residueFinset n r.val m) rfl) *
              ∏ t : Fin (F.intervals.length - 1), (ov t m r)!) :=
            Finset.prod_mul_distrib.symm
        _ = ∏ r : Fin m, ∏ t : Fin F.intervals.length, (sz t m r)! :=
            Finset.prod_congr rfl fun r _ ↦ card_pathFamily_residueFinset_mul_prod F r.val m
        _ = M m := Finset.prod_comm
    have hK_pos (m : ℕ) : 0 < K m :=
      Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    suffices hmul : P (s + 1) * (K s * K (s + 1)) ≤ P s * (K s * K (s + 1)) from
      Nat.le_of_mul_le_mul_right hmul (mul_pos (hK_pos s) (hK_pos (s + 1)))
    let last : Fin F.intervals.length := ⟨F.intervals.length - 1, by omega⟩
    let eSplit : Fin (F.intervals.length - 1) ≃ ↑(Finset.univ.erase last) :=
      { toFun := fun t ↦ ⟨⟨t.val, by omega⟩, Finset.mem_erase.mpr
          ⟨Fin.ne_of_lt (by simp [last]), Finset.mem_univ _⟩⟩
        invFun := fun t ↦ ⟨t.1.val, by
          have hlt := t.1.isLt
          have hne : t.1.val ≠ last.val := Fin.val_ne_of_ne (Finset.mem_erase.mp t.2).1
          dsimp [last] at hne; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsplit_M (m : ℕ) :
        M m = (∏ r : Fin m, (sz last m r)!) *
          ∏ t : Fin (F.intervals.length - 1), ∏ r : Fin m, (sz ⟨t.val, by omega⟩ m r)! := by
      rw [show M m = ∏ t : Fin F.intervals.length, ∏ r : Fin m, (sz t m r)! from rfl,
        ← Finset.mul_prod_erase Finset.univ (fun t ↦ ∏ r : Fin m, (sz t m r)!)
          (Finset.mem_univ last),
        ← Finset.prod_coe_sort (Finset.univ.erase last), ← eSplit.prod_comp]
      rfl
    have hlast_ineq :
        (∏ r : Fin (s + 1), (sz last (s + 1) r)!) ≤ ∏ r : Fin s, (sz last s r)! := by
      have h := nearlyEqual_prod_factorial_le hs (Nat.zero_le (F.starSize last))
        (ks := fun _ ↦ 0) (ks' := fun _ ↦ 0) (ms := sz last s) (ms' := sz last (s + 1))
        (by simp) (by simp)
        (sum_residueInterval_eq_starSize hs F last)
        (sum_residueInterval_eq_starSize (Nat.succ_pos s) F last)
        (isNearlyEqual_iff_le_add_one.mpr fun _ _ ↦ by omega)
        (isNearlyEqual_iff_le_add_one.mpr fun _ _ ↦ by omega)
        (card_residueInterval_nearlyEqual hs _ _)
        (card_residueInterval_nearlyEqual (Nat.succ_pos s) _ _)
      simpa using h
    have ht_ineq (t : Fin (F.intervals.length - 1)) :
        (∏ r : Fin s, (ov t s r)!) * (∏ r : Fin (s + 1), (sz ⟨t.val, by omega⟩ (s + 1) r)!) ≤
        (∏ r : Fin s, (sz ⟨t.val, by omega⟩ s r)!) * (∏ r : Fin (s + 1), (ov t (s + 1) r)!) :=
      nearlyEqual_prod_factorial_le hs (F.starOverlap_le_starSize t)
        (sum_residueInterval_eq_starOverlap hs F t)
        (sum_residueInterval_eq_starOverlap (Nat.succ_pos s) F t)
        (sum_residueInterval_eq_starSize hs F ⟨t.val, by omega⟩)
        (sum_residueInterval_eq_starSize (Nat.succ_pos s) F ⟨t.val, by omega⟩)
        (card_residueInterval_nearlyEqual hs _ _)
        (card_residueInterval_nearlyEqual (Nat.succ_pos s) _ _)
        (card_residueInterval_nearlyEqual hs _ _)
        (card_residueInterval_nearlyEqual (Nat.succ_pos s) _ _)
    have hprod_t := Finset.prod_le_prod
      (s := (Finset.univ : Finset (Fin (F.intervals.length - 1)))) fun t _ ↦ ht_ineq t
    simp only [Finset.prod_mul_distrib] at hprod_t
    have hKM : K s * M (s + 1) ≤ M s * K (s + 1) := by
      rw [hsplit_M s, hsplit_M (s + 1)]
      calc K s * ((∏ r : Fin (s + 1), (sz last (s + 1) r)!) *
              ∏ t : Fin (F.intervals.length - 1), ∏ r : Fin (s + 1),
                (sz ⟨t.val, by omega⟩ (s + 1) r)!)
          = (∏ r : Fin (s + 1), (sz last (s + 1) r)!) *
              (K s * ∏ t : Fin (F.intervals.length - 1), ∏ r : Fin (s + 1),
                (sz ⟨t.val, by omega⟩ (s + 1) r)!) := by ring
        _ ≤ (∏ r : Fin s, (sz last s r)!) *
              ((∏ t : Fin (F.intervals.length - 1), ∏ r : Fin s,
                (sz ⟨t.val, by omega⟩ s r)!) * K (s + 1)) :=
            Nat.mul_le_mul hlast_ineq hprod_t
        _ = _ := by ring
    calc P (s + 1) * (K s * K (s + 1))
        = K s * (P (s + 1) * K (s + 1)) := by ring
      _ = K s * M (s + 1) := by rw [hPM (s + 1)]
      _ ≤ M s * K (s + 1) := hKM
      _ = (P s * K s) * K (s + 1) := by rw [hPM s]
      _ = P s * (K s * K (s + 1)) := by ring

/-- Transitivity chain for `DescendingStarNetwork.prod_card_pathFamily_residueFinset_anti_succ`:
for any `1 ≤ s₁ ≤ s₂`, the `s₂`-part residue product is at most the `s₁`-part product. -/
theorem DescendingStarNetwork.prod_card_pathFamily_residueFinset_anti {n : ℕ}
    (F : DescendingStarNetwork n) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    ∏ r : Fin s₂, Nat.card (F.PathFamily (residueFinset n r.val s₂)
        (residueFinset n r.val s₂) rfl) ≤
      ∏ r : Fin s₁, Nat.card (F.PathFamily (residueFinset n r.val s₁)
        (residueFinset n r.val s₁) rfl) := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (F.prod_card_pathFamily_residueFinset_anti_succ (hs₁.trans_le hm)).trans ih

/-- **Theorem 6.4 (`\label{t:rmodsmain}`, antiadjacency matrix form over `ℕ`)**. -/
theorem IsAntiAdjUIO.prod_permanent_residueFinset_anti_succ {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {s : ℕ} (hs : 0 < s) :
    (∏ r : Fin (s + 1), (A.submatrix ((residueFinset n r.val (s + 1)).orderEmbOfFin rfl)
        ((residueFinset n r.val (s + 1)).orderEmbOfFin rfl)).permanent) ≤
      ∏ r : Fin s, (A.submatrix ((residueFinset n r.val s).orderEmbOfFin rfl)
        ((residueFinset n r.val s).orderEmbOfFin rfl)).permanent := by
  simp_rw [permanent_submatrix_eq_card_pathFamily hA]
  exact (antiadjToDSN hA).prod_card_pathFamily_residueFinset_anti_succ hs

/-- Monotonicity in `s` (`1 ≤ s₁ ≤ s₂`) for `IsAntiAdjUIO` over `ℕ`. -/
theorem IsAntiAdjUIO.prod_permanent_residueFinset_anti {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁)
    (hle : s₁ ≤ s₂) :
    (∏ r : Fin s₂, (A.submatrix ((residueFinset n r.val s₂).orderEmbOfFin rfl)
        ((residueFinset n r.val s₂).orderEmbOfFin rfl)).permanent) ≤
      ∏ r : Fin s₁, (A.submatrix ((residueFinset n r.val s₁).orderEmbOfFin rfl)
        ((residueFinset n r.val s₁).orderEmbOfFin rfl)).permanent := by
  simp_rw [permanent_submatrix_eq_card_pathFamily hA]
  exact (antiadjToDSN hA).prod_card_pathFamily_residueFinset_anti hs₁ hle

/-- **Theorem 6.4 (`\label{t:rmodsmain}`, over any ordered commutative semiring `R`)**. -/
theorem IsAntiAdjUIO.prod_permanent_toRing_residueFinset_anti_succ {n : ℕ} (R : Type*)
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {s : ℕ} (hs : 0 < s) :
    (∏ r : Fin (s + 1), ((IsAntiAdjUIO.toRing R A).submatrix
        ((residueFinset n r.val (s + 1)).orderEmbOfFin rfl)
        ((residueFinset n r.val (s + 1)).orderEmbOfFin rfl)).permanent) ≤
      ∏ r : Fin s, ((IsAntiAdjUIO.toRing R A).submatrix
        ((residueFinset n r.val s).orderEmbOfFin rfl)
        ((residueFinset n r.val s).orderEmbOfFin rfl)).permanent := by
  rw [prod_permanent_toRing_eq R hA, prod_permanent_toRing_eq R hA]
  exact_mod_cast Nat.mono_cast
    ((antiadjToDSN hA).prod_card_pathFamily_residueFinset_anti_succ hs)

/-- **Theorem 6.4 (`\label{t:rmodsmain}`, unit interval order poset form under Algorithm 2.2)**. -/
theorem IsARLabeling.prod_permanent_residueFinset_anti_succ {α : Type*} [Fintype α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] {n : ℕ} {e : Fin n ≃ α}
    (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) {s : ℕ} (hs : 0 < s) :
    (∏ r : Fin (s + 1), ((posetAntiAdj e).submatrix
        ((residueFinset n r.val (s + 1)).orderEmbOfFin rfl)
        ((residueFinset n r.val (s + 1)).orderEmbOfFin rfl)).permanent) ≤
      ∏ r : Fin s, ((posetAntiAdj e).submatrix
        ((residueFinset n r.val s).orderEmbOfFin rfl)
        ((residueFinset n r.val s).orderEmbOfFin rfl)).permanent :=
  (he.isAntiAdjUIO hα).prod_permanent_residueFinset_anti_succ hs

private lemma permanent_submatrix_congr {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) {S T : Finset (Fin n)} (hST : S = T) :
    (M.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      (M.submatrix (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)).permanent := by
  subst hST; rfl

private lemma prod_fin2_residueFinset_eq_even_odd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    (∏ r : Fin 2, (A.submatrix ((residueFinset n r.val 2).orderEmbOfFin rfl)
        ((residueFinset n r.val 2).orderEmbOfFin rfl)).permanent) =
      (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
          ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
          ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent := by
  rw [Fin.prod_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [permanent_submatrix_congr A (residueFinset_zero_two n),
    permanent_submatrix_congr A (residueFinset_one_two n)]

/-- **Corollary 6.5 (`main.tex:3318-3322`)**: combining Theorem 5.1 and Theorem 6.4, for every
`s ≥ 2` and every `h : ℕ`,
$\prod_{r=0}^{s-1} \mathrm{perm}(A_{[1,n]_r^s,[1,n]_r^s}) \le
\mathrm{perm}(A_{[1,h],[1,h]}) \mathrm{perm}(A_{[h+1,n],[h+1,n]})$. -/
theorem IsAntiAdjUIO.prod_permanent_residueFinset_le_prefix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {s : ℕ} (hs : 2 ≤ s) (h : ℕ) :
    (∏ r : Fin s, (A.submatrix ((residueFinset n r.val s).orderEmbOfFin rfl)
        ((residueFinset n r.val s).orderEmbOfFin rfl)).permanent) ≤
      (A.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
          ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
          ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent := by
  have h2 := hA.prod_permanent_residueFinset_anti (by decide : 0 < 2) hs
  rw [prod_fin2_residueFinset_eq_even_odd] at h2
  exact h2.trans (hA.permanent_even_odd_le_prefix h)

/-- **Corollary 6.5 (over any ordered commutative semiring `R`)**. -/
theorem IsAntiAdjUIO.prod_permanent_toRing_residueFinset_le_prefix {n : ℕ} (R : Type*)
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {s : ℕ} (hs : 2 ≤ s) (h : ℕ) :
    (∏ r : Fin s, ((IsAntiAdjUIO.toRing R A).submatrix
        ((residueFinset n r.val s).orderEmbOfFin rfl)
        ((residueFinset n r.val s).orderEmbOfFin rfl)).permanent) ≤
      ((IsAntiAdjUIO.toRing R A).submatrix ((prefixFinset n h).orderEmbOfFin rfl)
          ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
        ((IsAntiAdjUIO.toRing R A).submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
          ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent := by
  rw [prod_permanent_toRing_eq R hA, permanent_toRing_submatrix_eq, permanent_toRing_submatrix_eq]
  rw [← Nat.cast_mul]
  refine Nat.mono_cast ?_
  simpa only [← permanent_submatrix_eq_card_pathFamily hA] using
    hA.prod_permanent_residueFinset_le_prefix hs h

/-- **Corollary 6.6 (`main.tex:3325-3329`)**: combining Theorem 5.2 and Theorem 6.4, for every
`s ≥ 2` and `i : Fin n`,
$\prod_{r=0}^{s-1} \mathrm{perm}(A_{[1,n]_r^s,[1,n]_r^s}) \le
\mathrm{perm}(A_{[n]\setminus\{i\},[n]\setminus\{i\}}) \mathrm{perm}(A_{\{i\},\{i\}})$. -/
theorem IsAntiAdjUIO.prod_permanent_residueFinset_le_compl_singleton {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {s : ℕ} (hs : 2 ≤ s) (i : Fin n) :
    (∏ r : Fin s, (A.submatrix ((residueFinset n r.val s).orderEmbOfFin rfl)
        ((residueFinset n r.val s).orderEmbOfFin rfl)).permanent) ≤
      (A.submatrix (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)
          (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)).permanent *
        (A.submatrix (({i} : Finset (Fin n)).orderEmbOfFin rfl)
          (({i} : Finset (Fin n)).orderEmbOfFin rfl)).permanent := by
  have h2 := hA.prod_permanent_residueFinset_anti (by decide : 0 < 2) hs
  rw [prod_fin2_residueFinset_eq_even_odd] at h2
  exact h2.trans (hA.permanent_even_odd_le_compl_singleton i)

/-- **Corollary 6.6 (over any ordered commutative semiring `R`)**. -/
theorem IsAntiAdjUIO.prod_permanent_toRing_residueFinset_le_compl_singleton {n : ℕ} (R : Type*)
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) {s : ℕ} (hs : 2 ≤ s) (i : Fin n) :
    (∏ r : Fin s, ((IsAntiAdjUIO.toRing R A).submatrix
        ((residueFinset n r.val s).orderEmbOfFin rfl)
        ((residueFinset n r.val s).orderEmbOfFin rfl)).permanent) ≤
      ((IsAntiAdjUIO.toRing R A).submatrix (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)
          (({i}ᶜ : Finset (Fin n)).orderEmbOfFin rfl)).permanent *
        ((IsAntiAdjUIO.toRing R A).submatrix (({i} : Finset (Fin n)).orderEmbOfFin rfl)
          (({i} : Finset (Fin n)).orderEmbOfFin rfl)).permanent := by
  rw [prod_permanent_toRing_eq R hA, permanent_toRing_submatrix_eq, permanent_toRing_submatrix_eq]
  rw [← Nat.cast_mul]
  refine Nat.mono_cast ?_
  simpa only [← permanent_submatrix_eq_card_pathFamily hA] using
    hA.prod_permanent_residueFinset_le_compl_singleton hs i

/-- Explicit `9 × 9` chain (`main.tex:3233-3243`): for any $A \in \mathcal{A}_9$,
$\prod_{r < 9} \le \prod_{r < 8} \le \cdots \le \prod_{r < 4} \le \prod_{r < 3} \le \prod_{r < 2}
\le \mathrm{perm}(A)$, identifying the `s = 9` product with $\prod_i A_{i, i}$ and the `s = 1`
product with $\mathrm{perm}(A)$. -/
theorem example_chain_nine {A : Matrix (Fin 9) (Fin 9) ℕ} (hA : IsAntiAdjUIO A) :
    (∏ r : Fin 9, (A.submatrix ((residueFinset 9 r.val 9).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 9).orderEmbOfFin rfl)).permanent) = ∏ i : Fin 9, A i i ∧
    (∏ r : Fin 9, (A.submatrix ((residueFinset 9 r.val 9).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 9).orderEmbOfFin rfl)).permanent) ≤
      (∏ r : Fin 8, (A.submatrix ((residueFinset 9 r.val 8).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 8).orderEmbOfFin rfl)).permanent) ∧
    (∏ r : Fin 8, (A.submatrix ((residueFinset 9 r.val 8).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 8).orderEmbOfFin rfl)).permanent) ≤
      (∏ r : Fin 4, (A.submatrix ((residueFinset 9 r.val 4).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 4).orderEmbOfFin rfl)).permanent) ∧
    (∏ r : Fin 4, (A.submatrix ((residueFinset 9 r.val 4).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 4).orderEmbOfFin rfl)).permanent) ≤
      (∏ r : Fin 3, (A.submatrix ((residueFinset 9 r.val 3).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 3).orderEmbOfFin rfl)).permanent) ∧
    (∏ r : Fin 3, (A.submatrix ((residueFinset 9 r.val 3).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 3).orderEmbOfFin rfl)).permanent) ≤
      (∏ r : Fin 2, (A.submatrix ((residueFinset 9 r.val 2).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 2).orderEmbOfFin rfl)).permanent) ∧
    (∏ r : Fin 2, (A.submatrix ((residueFinset 9 r.val 2).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 2).orderEmbOfFin rfl)).permanent) ≤
      (∏ r : Fin 1, (A.submatrix ((residueFinset 9 r.val 1).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 1).orderEmbOfFin rfl)).permanent) ∧
    (∏ r : Fin 1, (A.submatrix ((residueFinset 9 r.val 1).orderEmbOfFin rfl)
        ((residueFinset 9 r.val 1).orderEmbOfFin rfl)).permanent) = A.permanent := by
  have hs9 : (∏ r : Fin 9, (A.submatrix ((residueFinset 9 r.val 9).orderEmbOfFin rfl)
      ((residueFinset 9 r.val 9).orderEmbOfFin rfl)).permanent) = ∏ i : Fin 9, A i i := by
    let g : Fin 9 ≃ Fin 9 :=
      { toFun := fun r ↦ ⟨(r.val + 8) % 9, Nat.mod_lt _ (by decide)⟩
        invFun := fun i ↦ ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
        left_inv := fun r ↦ Fin.ext (by dsimp; omega)
        right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
    have hterm (r : Fin 9) :
        (A.submatrix ((residueFinset 9 r.val 9).orderEmbOfFin rfl)
          ((residueFinset 9 r.val 9).orderEmbOfFin rfl)).permanent = A (g r) (g r) := by
      have hrs : residueFinset 9 r.val 9 = {g r} := by
        ext i
        rw [mem_residueFinset, Finset.mem_singleton, Fin.ext_iff]
        dsimp [g]
        omega
      have hcard : (residueFinset 9 r.val 9).card = 1 := by rw [hrs]; simp
      have hpt : ∀ x : Fin 1,
          ((residueFinset 9 r.val 9).orderEmbOfFin rfl) (Fin.cast hcard.symm x) =
            (fun _ : Fin 1 ↦ g r) x := fun x ↦ by
        have hm := Finset.orderEmbOfFin_mem (residueFinset 9 r.val 9) rfl
          (Fin.cast hcard.symm x)
        dsimp only
        rw [← Finset.mem_singleton, ← hrs]
        exact hm
      rw [permanent_submatrix_cast A (residueFinset 9 r.val 9) hcard hpt, Matrix.permanent_unique]
      rfl
    simp_rw [hterm]
    exact Fintype.prod_equiv g _ _ fun _ ↦ rfl
  have hs1 : (∏ r : Fin 1, (A.submatrix ((residueFinset 9 r.val 1).orderEmbOfFin rfl)
      ((residueFinset 9 r.val 1).orderEmbOfFin rfl)).permanent) = A.permanent := by
    rw [Fin.prod_univ_one]
    dsimp only [Fin.val_zero]
    rw [permanent_submatrix_congr A (residueFinset_zero_one 9), permanent_submatrix_univ]
  exact ⟨hs9,
    hA.prod_permanent_residueFinset_anti (by decide) (by decide),
    hA.prod_permanent_residueFinset_anti (by decide) (by decide),
    hA.prod_permanent_residueFinset_anti (by decide) (by decide),
    hA.prod_permanent_residueFinset_anti (by decide) (by decide),
    hA.prod_permanent_residueFinset_anti (by decide) (by decide),
    hs1⟩

end ModuloSChains

/-! ### 6. Section 10: Three-Block Modulo-`3` Open Conjecture -/

section OpenProblems

/-- **Conjecture 10.1 (`main.tex:6356-6365`)**: for every `n`-element unit interval order
antiadjacency matrix $A \in \mathcal{A}_n$ and $1 \le h_1 < h_2 \le n$, with
$I = [1, n]_0^3$, $J = [1, n]_1^3$, $K = [1, n]_2^3$,
$$
  \mathrm{perm}(A_{[1, h_1], [1, h_1]}) \mathrm{perm}(A_{[h_1, h_2], [h_1, h_2]})
    \mathrm{perm}(A_{[h_2, n], [h_2, n]})
  \ge \mathrm{perm}(A_{I, I}) \mathrm{perm}(A_{J, J}) \mathrm{perm}(A_{K, K}).
$$
Formalized strictly as a `Prop` definition (not an axiom). -/
@[expose] def ThreeBlockModThreeConjecture : Prop :=
  ∀ (n h₁ h₂ : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
    IsAntiAdjUIO A → 1 ≤ h₁ → h₁ < h₂ → h₂ ≤ n →
      let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val + 1 ≤ h₁
      let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ h₁ ≤ i.val + 1 ∧ i.val + 1 ≤ h₂
      let S₃ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ h₂ ≤ i.val + 1
      (A.submatrix ((residueFinset n 0 3).orderEmbOfFin rfl)
          ((residueFinset n 0 3).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((residueFinset n 1 3).orderEmbOfFin rfl)
          ((residueFinset n 1 3).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((residueFinset n 2 3).orderEmbOfFin rfl)
          ((residueFinset n 2 3).orderEmbOfFin rfl)).permanent ≤
      (A.submatrix (S₁.orderEmbOfFin rfl) (S₁.orderEmbOfFin rfl)).permanent *
        (A.submatrix (S₂.orderEmbOfFin rfl) (S₂.orderEmbOfFin rfl)).permanent *
        (A.submatrix (S₃.orderEmbOfFin rfl) (S₃.orderEmbOfFin rfl)).permanent

theorem threeBlockModThreeConjecture_def :
    ThreeBlockModThreeConjecture ↔
      ∀ (n h₁ h₂ : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
        IsAntiAdjUIO A → 1 ≤ h₁ → h₁ < h₂ → h₂ ≤ n →
          let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val + 1 ≤ h₁
          let S₂ : Finset (Fin n) :=
            Finset.univ.filter fun i : Fin n ↦ h₁ ≤ i.val + 1 ∧ i.val + 1 ≤ h₂
          let S₃ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ h₂ ≤ i.val + 1
          (A.submatrix ((residueFinset n 0 3).orderEmbOfFin rfl)
              ((residueFinset n 0 3).orderEmbOfFin rfl)).permanent *
            (A.submatrix ((residueFinset n 1 3).orderEmbOfFin rfl)
              ((residueFinset n 1 3).orderEmbOfFin rfl)).permanent *
            (A.submatrix ((residueFinset n 2 3).orderEmbOfFin rfl)
              ((residueFinset n 2 3).orderEmbOfFin rfl)).permanent ≤
          (A.submatrix (S₁.orderEmbOfFin rfl) (S₁.orderEmbOfFin rfl)).permanent *
            (A.submatrix (S₂.orderEmbOfFin rfl) (S₂.orderEmbOfFin rfl)).permanent *
            (A.submatrix (S₃.orderEmbOfFin rfl) (S₃.orderEmbOfFin rfl)).permanent :=
  Iff.rfl

end OpenProblems

end Papers.arxiv_2610_04809
