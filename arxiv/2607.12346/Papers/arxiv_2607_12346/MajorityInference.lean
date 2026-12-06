module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Degree Lower Bounds for Torus Polynomials and $MAJORITY$ vs $ACC^0$", arXiv:2607.12346 (v1),
   https://arxiv.org/abs/2607.12346. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12346.MajorityPlan
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Plan for Majority: Isolators, Value Inference, and Paired Vectors (`arXiv:2607.12346`, §3)

This module formalizes the second half of Section 3 (`maj_plan.tex`) — `ε`-isolators, the
Bun–Thaler square-root inference expression `R_{a, a'}` and Theorem 3.5 (`thm:inferz`), and the
paired-coordinate nullspace vectors of Construction 3 and Lemma 3.6 (`lem:orthvec`):

* Definition 2 (`ε`-isolator, `maj_plan.tex:189`): `IsIsolator`.
* Theorem 3.4 (unlabeled, `maj_plan.tex:200`): `exists_isolator_of_sq_le_card`.
* Theorem 3.5 (`thm:inferz`, `maj_plan.tex:206`): `inferExpr` (`R_{a, a'}`),
  `inferWitnessVec`, `isGood_of_inferExpr_gt`, and `unique_int_of_inferExpr_le`.
* Construction 3 (`cons:orthvec`, `maj_plan.tex:310`): `orthPair`, `orthVec`.
* Lemma 3.6 (`lem:orthvec`, `maj_plan.tex:328`): `matM_mulVec_orthVec`, plus nontriviality witness
  `orthVec_ne_zero`.
-/

public section

namespace Papers.arxiv_2607_12346

open Finset Cslib Cslib.BitString PaperLib PaperLib.TorusPolynomial
open scoped _root_.Matrix

/-! ### Definition 2 (`ε`-isolator), Theorem 3.4, and Theorem 3.5 (`thm:inferz`) -/

/-- **Definition 2** (`ε`-isolator, `maj_plan.tex:189`): a vector `γ ∈ ker M(n, d)` is an
`ε`-isolator for a set `a ⊆ [n]` (with respect to `f`) if fixing `Z(b) ∈ ℤ` for all strict subsets
`b ⊂ a` leaves at most one integer value for `Z(a)` satisfying `|⟨Z + f / 2, γ⟩| ≤ ε ‖γ‖₁`
(regardless of values of `Z` outside `a`). -/
@[expose]
def IsIsolator (n d : ℕ) (ε : ℝ) (f : BooleanFunction n) (a : Finset (Fin n))
    (γ : Finset (Fin n) → ℝ) : Prop :=
  matM n d *ᵥ γ = 0 ∧
    ∀ Z₁ Z₂ : Finset (Fin n) → ℤ,
      (∀ b : Finset (Fin n), b ⊂ a → Z₁ b = Z₂ b) →
      |dualTarget f Z₁ ⬝ᵥ γ| ≤ ε * l1Norm γ →
      |dualTarget f Z₂ ⬝ᵥ γ| ≤ ε * l1Norm γ →
      Z₁ a = Z₂ a

/-- The rational-linear inference expression `R_{a, a'}` from **Theorem 3.5**
(`thm:inferz`, `maj_plan.tex:213`):
`R_{a, a'} = 2 ∑_{i = 1}^{d + 1} (-1)^i · (C(d + 1, i) / C(d + i + 1, i)) ·
  (1 / C((d + 1)², i²)) ∑_{a' ⊆ b ⊆ a, |b| = |a| - i²} (Z(b) + f(b) / 2)`. -/
@[expose]
noncomputable def inferExpr {n : ℕ} (d : ℕ) (f : BooleanFunction n) (Z : Finset (Fin n) → ℤ)
    (a a' : Finset (Fin n)) : ℝ :=
  2 * ∑ i ∈ Icc 1 (d + 1),
    (-1 : ℝ) ^ i * (((d + 1).choose i : ℝ) / ((d + i + 1).choose i : ℝ)) *
      ((∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b ∧ #b = #a - i ^ 2), dualTarget f Z b) /
        (((d + 1) ^ 2).choose (i ^ 2) : ℝ))

/-- Product of `((u : ℝ) - (c : ℝ))` over `Icc 1 (c - 1)` equals `(-1)^(c - 1) * (c - 1)!`. -/
private lemma prod_Icc_sub_left (c : ℕ) :
    ∏ u ∈ Icc 1 (c - 1), ((u : ℝ) - (c : ℝ)) = (-1 : ℝ) ^ (c - 1) * ((c - 1).factorial : ℝ) := by
  have h1 : ∀ k : ℕ, ∏ j ∈ range k, (-((j + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
  rw [← h1 (c - 1)]
  refine Finset.prod_bij (fun u _ ↦ c - 1 - u) ?_ ?_ ?_ ?_
  · intro u hu; have := mem_Icc.mp hu; rw [mem_range]; omega
  · intro x hx y hy h; have := mem_Icc.mp hx; have := mem_Icc.mp hy; omega
  · intro j hj; have := mem_range.mp hj
    exact ⟨c - 1 - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    have hmem := mem_Icc.mp hu
    have hcast : ((c - 1 - u + 1 : ℕ) : ℝ) = (c : ℝ) - (u : ℝ) := by
      exact_mod_cast (by omega : ((c - 1 - u + 1 : ℕ) : ℤ) = (c : ℤ) - (u : ℤ))
    linarith

/-- Product of `((u : ℝ) - (c : ℝ))` over `Icc (c + 1) M` equals `(M - c)!` when `c ≤ M`. -/
private lemma prod_Icc_sub_right {c M : ℕ} (h : c ≤ M) :
    ∏ u ∈ Icc (c + 1) M, ((u : ℝ) - (c : ℝ)) = ((M - c).factorial : ℝ) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
      rw [show Icc (c + 1) (M + 1) = insert (M + 1) (Icc (c + 1) M) by
        ext u; simp only [mem_Icc, mem_insert]; omega,
        prod_insert (by simp), ih, show M + 1 - c = (M - c) + 1 by omega, Nat.factorial_succ]
      have hcast : ((M + 1 : ℕ) : ℝ) - (c : ℝ) = ((M - c : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : (M + 1 : ℤ) - c = (M - c : ℕ) + 1)
      rw [hcast]; push_cast; ring

/-- Product of `((j : ℝ) + (i : ℝ))` over `Icc 1 m` equals `(m + i)! / i!`. -/
private lemma prod_Icc_add (m i : ℕ) :
    (∏ j ∈ Icc 1 m, ((j : ℝ) + (i : ℝ))) * (i.factorial : ℝ) = ((m + i).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
        ext j; simp only [mem_Icc, mem_insert]; omega,
        prod_insert (by simp), mul_assoc, ih, show m + 1 + i = (m + i) + 1 by omega,
        Nat.factorial_succ]
      push_cast; ring

/-- Exact Bun–Thaler square-root dual polynomial coefficient identity (`maj_plan.tex:270–280`):
for `m = d + 1 ≥ 1`, `I = {m² - j² : 0 ≤ j ≤ m}`, and `q = genRayPoly (m²) I`, we have
`0 < q(m²)` and for every `i ∈ Icc 1 m`,
`C(m², i²) · (-1)^(i²) · q(m² - i²) / q(m²) = (-1)^i · 2 · C(m, i) / C(m + i, i)`. -/
private lemma sq_genRayPoly_ratio {m : ℕ} (_hm : 1 ≤ m) :
    let I : Finset ℕ := (range (m + 1)).image fun j ↦ m ^ 2 - j ^ 2
    let q : Polynomial ℝ := genRayPoly (m ^ 2) I
    0 < q.eval ((m ^ 2 : ℕ) : ℝ) ∧
      ∀ i ∈ Icc 1 m,
        ((m ^ 2).choose (i ^ 2) : ℝ) *
          ((-1 : ℝ) ^ (i ^ 2) * q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) /
            q.eval ((m ^ 2 : ℕ) : ℝ)) =
        (-1 : ℝ) ^ i * 2 * ((m.choose i : ℝ) / ((m + i).choose i : ℝ)) := by
  intro I q
  let sqFn : ℕ → ℕ := fun j ↦ j ^ 2
  let sqSet : Finset ℕ := (Icc 1 m).image sqFn
  have hsq_sub : sqSet ⊆ Icc 1 (m ^ 2) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by dsimp [sqFn]; nlinarith, Nat.pow_le_pow_left hjm 2⟩
  let U : Finset ℕ := Icc 1 (m ^ 2) \ sqSet
  have hq_prod : ∀ c ≤ m ^ 2,
      q.eval (((m ^ 2 - c : ℕ) : ℝ)) = ∏ u ∈ U, ((u : ℝ) - (c : ℝ)) := by
    intro c hc
    simp only [q, eval_genRayPoly]
    refine Finset.prod_bij (fun s _ ↦ m ^ 2 - s) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsr, hsI⟩ := mem_sdiff.mp hs
      have hs_le : s ≤ m ^ 2 := Nat.lt_succ_iff.mp (mem_range.mp hsr)
      have hs_ne : s ≠ m ^ 2 :=
        fun h ↦ hsI (mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [h]⟩)
      refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun hsq ↦ hsI ?_⟩
      obtain ⟨j, hj, hju⟩ := mem_image.mp hsq
      have hjm : j ≤ m := (mem_Icc.mp hj).2
      have hjsq : j ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hjm 2
      dsimp [sqFn] at hju
      exact mem_image.mpr ⟨j, mem_range.mpr (by omega), by omega⟩
    · intro a ha b hb h
      have ha_le : a ≤ m ^ 2 := Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp ha).1)
      have hb_le : b ≤ m ^ 2 := Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp hb).1)
      omega
    · intro u hu
      obtain ⟨huI, husq⟩ := mem_sdiff.mp hu
      obtain ⟨hu1, hum⟩ := mem_Icc.mp huI
      refine ⟨m ^ 2 - u, mem_sdiff.mpr ⟨mem_range.mpr (by omega), fun hI ↦ husq ?_⟩, by omega⟩
      obtain ⟨j, hj, hju⟩ := mem_image.mp hI
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjsq : j ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hjm 2
      have huj : u = j ^ 2 := by omega
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0] at huj
        omega
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjm⟩, huj.symm⟩
    · intro s hs
      have hs_le : s ≤ m ^ 2 := Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp hs).1)
      exact_mod_cast (by omega : (m ^ 2 - c : ℕ) - (s : ℤ) = (m ^ 2 - s : ℕ) - (c : ℤ))
  have hqm2 : q.eval ((m ^ 2 : ℕ) : ℝ) = ∏ u ∈ U, (u : ℝ) := by
    simpa using hq_prod 0 (Nat.zero_le _)
  have hqm2_pos : 0 < q.eval ((m ^ 2 : ℕ) : ℝ) := by
    rw [hqm2]
    exact Finset.prod_pos fun u hu ↦ Nat.cast_pos.mpr (mem_Icc.mp (mem_sdiff.mp hu).1).1
  have hsq_inj : Set.InjOn sqFn (Icc 1 m : Set ℕ) := by
    intro a _ b _ h; dsimp [sqFn] at h; nlinarith
  have hqm2_fac : q.eval ((m ^ 2 : ℕ) : ℝ) * ((m.factorial : ℝ) ^ 2) =
      (((m ^ 2).factorial : ℕ) : ℝ) := by
    have hsq_prod : ∏ u ∈ sqSet, (u : ℝ) = (m.factorial : ℝ) ^ 2 := by
      rw [prod_image hsq_inj]
      have h1 : ∏ j ∈ Icc 1 m, ((sqFn j : ℕ) : ℝ) = (∏ j ∈ Icc 1 m, (j : ℝ)) ^ 2 := by
        rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ ↦ by simp [sqFn]
      have h2 : ∏ j ∈ Icc 1 m, (j : ℝ) = (m.factorial : ℝ) := by
        simpa using prod_Icc_add m 0
      rw [h1, h2]
    rw [hqm2, ← hsq_prod, prod_sdiff hsq_sub]
    simpa using prod_Icc_add (m ^ 2) 0
  refine ⟨hqm2_pos, fun i hi ↦ ?_⟩
  obtain ⟨hi1, him⟩ := mem_Icc.mp hi
  have hisq_le : i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left him 2
  have hisq_ge1 : 1 ≤ i ^ 2 := by nlinarith
  let Pdiff : ℝ := ∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) ^ 2 - (i : ℝ) ^ 2)
  have hq_mul_Pdiff : q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) * Pdiff =
      (-1 : ℝ) ^ (i ^ 2 - 1) * (((i ^ 2 - 1).factorial : ℝ) *
        ((m ^ 2 - i ^ 2).factorial : ℝ)) := by
    let imgEr : Finset ℕ := ((Icc 1 m).erase i).image sqFn
    have hunion : U ∪ imgEr = (Icc 1 (m ^ 2)).erase (i ^ 2) := by
      ext u
      simp only [U, sqSet, imgEr, sqFn, mem_union, mem_sdiff, mem_image, mem_erase, mem_Icc]
      constructor
      · rintro (⟨hu, hnsq⟩ | ⟨j, ⟨hji, hj⟩, rfl⟩)
        · exact ⟨fun h ↦ hnsq ⟨i, ⟨hi1, him⟩, h.symm⟩, hu⟩
        · exact ⟨fun h ↦ hji (by nlinarith), by nlinarith, Nat.pow_le_pow_left hj.2 2⟩
      · rintro ⟨hne, hu⟩
        by_cases hsq : ∃ j, (1 ≤ j ∧ j ≤ m) ∧ j ^ 2 = u
        · obtain ⟨j, hj, rfl⟩ := hsq
          exact Or.inr ⟨j, ⟨fun h ↦ hne (h ▸ rfl), hj⟩, rfl⟩
        · exact Or.inl ⟨hu, hsq⟩
    have himg_sub : imgEr ⊆ sqSet := Finset.image_subset_image (erase_subset i (Icc 1 m))
    have hdisj : Disjoint U imgEr := disjoint_sdiff_self_left.mono_right himg_sub
    have himg_prod : ∏ u ∈ imgEr, ((u : ℝ) - ((i ^ 2 : ℕ) : ℝ)) = Pdiff := by
      rw [prod_image (hsq_inj.mono (coe_subset.mpr (erase_subset i (Icc 1 m))))]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [sqFn]
    have hlhs : q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) * Pdiff =
        ∏ u ∈ (Icc 1 (m ^ 2)).erase (i ^ 2), ((u : ℝ) - ((i ^ 2 : ℕ) : ℝ)) := by
      rw [hq_prod (i ^ 2) hisq_le, ← himg_prod, ← prod_union hdisj, hunion]
    have hsplit_er : (Icc 1 (m ^ 2)).erase (i ^ 2) =
        Icc 1 (i ^ 2 - 1) ∪ Icc (i ^ 2 + 1) (m ^ 2) := by
      ext u; simp only [mem_erase, mem_Icc, mem_union]; omega
    have hdisj_er : Disjoint (Icc 1 (i ^ 2 - 1)) (Icc (i ^ 2 + 1) (m ^ 2)) := by
      rw [disjoint_left]; intro u h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hlhs, hsplit_er, prod_union hdisj_er, prod_Icc_sub_left (i ^ 2),
      prod_Icc_sub_right hisq_le, mul_assoc]
  have hPdiff_val : 2 * ((i : ℝ) ^ 2) * Pdiff =
      (-1 : ℝ) ^ (i - 1) * ((m - i).factorial : ℝ) * ((m + i).factorial : ℝ) := by
    have hfac_split : Pdiff =
        (∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) - (i : ℝ))) *
          (∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) + (i : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    have hminus : ∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) - (i : ℝ)) =
        (-1 : ℝ) ^ (i - 1) * ((i - 1).factorial : ℝ) * ((m - i).factorial : ℝ) := by
      have hsp : (Icc 1 m).erase i = Icc 1 (i - 1) ∪ Icc (i + 1) m := by
        ext j; simp only [mem_erase, mem_Icc, mem_union]; omega
      have hdj : Disjoint (Icc 1 (i - 1)) (Icc (i + 1) m) := by
        rw [disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsp, prod_union hdj, prod_Icc_sub_left i, prod_Icc_sub_right him]
    have hplus : (2 * (i : ℝ)) * (∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) + (i : ℝ))) *
        (i.factorial : ℝ) = ((m + i).factorial : ℝ) := by
      have hmul := Finset.mul_prod_erase (Icc 1 m) (fun j ↦ (j : ℝ) + (i : ℝ)) hi
      rw [show (i : ℝ) + (i : ℝ) = 2 * (i : ℝ) by ring] at hmul
      rw [hmul, prod_Icc_add]
    have hifac : (i : ℝ) * ((i - 1).factorial : ℝ) = (i.factorial : ℝ) := by
      conv_rhs => rw [show i = (i - 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      rw [show ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) by exact_mod_cast Nat.sub_add_cancel hi1]
    rw [hfac_split, hminus]
    calc 2 * (i : ℝ) ^ 2 *
          ((-1 : ℝ) ^ (i - 1) * ((i - 1).factorial : ℝ) * ((m - i).factorial : ℝ) *
            ∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) + (i : ℝ)))
        = (-1 : ℝ) ^ (i - 1) * ((m - i).factorial : ℝ) *
            ((i : ℝ) * ((i - 1).factorial : ℝ)) *
            (2 * (i : ℝ) * ∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) + (i : ℝ))) := by ring
      _ = (-1 : ℝ) ^ (i - 1) * ((m - i).factorial : ℝ) *
            (2 * (i : ℝ) * (∏ j ∈ (Icc 1 m).erase i, ((j : ℝ) + (i : ℝ))) *
              (i.factorial : ℝ)) := by
          rw [hifac]; ring
      _ = (-1 : ℝ) ^ (i - 1) * ((m - i).factorial : ℝ) * ((m + i).factorial : ℝ) := by
          rw [hplus]
  have hPdiff_ne : Pdiff ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPdiff_val
    have hne : (-1 : ℝ) ^ (i - 1) * ((m - i).factorial : ℝ) * ((m + i).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))
        (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
    exact hne hPdiff_val.symm
  have hch_m2 : ((m ^ 2).choose (i ^ 2) : ℝ) * ((i ^ 2).factorial : ℝ) *
      ((m ^ 2 - i ^ 2).factorial : ℝ) = ((m ^ 2).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hisq_le
  have hch_mi : (m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hch_mpi : ((m + i).choose i : ℝ) * (i.factorial : ℝ) * (m.factorial : ℝ) =
      ((m + i).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left i m)
    rw [Nat.add_sub_cancel_right] at h
    exact_mod_cast h
  have hisq_fac : ((i : ℝ) ^ 2) * ((i ^ 2 - 1).factorial : ℝ) = ((i ^ 2).factorial : ℝ) := by
    have hnat : (i ^ 2) * (i ^ 2 - 1).factorial = (i ^ 2).factorial := by
      conv_rhs => rw [show i ^ 2 = (i ^ 2 - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hisq_ge1]
    exact_mod_cast hnat
  have hsign : (-1 : ℝ) ^ (i ^ 2) * (-1 : ℝ) ^ (i ^ 2 - 1) =
      (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - 1) := by
    rw [← pow_add, ← pow_add, show i ^ 2 + (i ^ 2 - 1) = 2 * (i ^ 2 - 1) + 1 by omega,
      show i + (i - 1) = 2 * (i - 1) + 1 by omega, pow_add, pow_add, pow_mul, pow_mul,
      neg_one_sq, one_pow, one_pow]
  have hmpi_ne : ((m + i).choose i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left i m)).ne'
  have hqm2_ne : q.eval ((m ^ 2 : ℕ) : ℝ) ≠ 0 := hqm2_pos.ne'
  have hmfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hifac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hmif_ne : ((m - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have h2i_ne : (2 * (i : ℝ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  field_simp
  apply mul_right_cancel₀ hPdiff_ne
  apply mul_right_cancel₀ h2i_ne
  apply mul_right_cancel₀ (pow_ne_zero 2 hmfac_ne)
  apply mul_right_cancel₀ hifac_ne
  apply mul_right_cancel₀ hmif_ne
  calc ((m ^ 2).choose (i ^ 2) : ℝ) * (-1 : ℝ) ^ (i ^ 2) *
        q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) *
        ((m + i).choose i : ℝ) * Pdiff * (2 * (i : ℝ) ^ 2) * (m.factorial : ℝ) ^ 2 *
        (i.factorial : ℝ) * ((m - i).factorial : ℝ)
      = 2 * ((m ^ 2).choose (i ^ 2) : ℝ) *
          ((i : ℝ) ^ 2 * (q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) * Pdiff)) *
          (-1 : ℝ) ^ (i ^ 2) *
          (((m + i).choose i : ℝ) * (i.factorial : ℝ) * (m.factorial : ℝ)) *
          (m.factorial : ℝ) * ((m - i).factorial : ℝ) := by ring
    _ = 2 * ((-1 : ℝ) ^ (i ^ 2) * (-1 : ℝ) ^ (i ^ 2 - 1)) *
          (((m ^ 2).choose (i ^ 2) : ℝ) * ((i : ℝ) ^ 2 * ((i ^ 2 - 1).factorial : ℝ)) *
            ((m ^ 2 - i ^ 2).factorial : ℝ)) *
          ((m + i).factorial : ℝ) * (m.factorial : ℝ) * ((m - i).factorial : ℝ) := by
          rw [hq_mul_Pdiff, hch_mpi]; ring
    _ = 2 * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - 1)) * ((m ^ 2).factorial : ℝ) *
          ((m + i).factorial : ℝ) * (m.factorial : ℝ) * ((m - i).factorial : ℝ) := by
          rw [hsign, hisq_fac, hch_m2]
    _ = (-1 : ℝ) ^ i * 2 * ((m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ)) *
          (q.eval ((m ^ 2 : ℕ) : ℝ) * (m.factorial : ℝ) ^ 2) *
          ((-1 : ℝ) ^ (i - 1) * ((m - i).factorial : ℝ) * ((m + i).factorial : ℝ)) := by
          rw [hch_mi, hqm2_fac]; ring
    _ = q.eval ((m ^ 2 : ℕ) : ℝ) * (-1 : ℝ) ^ i * 2 * (m.choose i : ℝ) * Pdiff *
          (2 * (i : ℝ) ^ 2) * (m.factorial : ℝ) ^ 2 * (i.factorial : ℝ) *
          ((m - i).factorial : ℝ) := by
          rw [← hPdiff_val]; ring

/-- Explicit dual vector `γ̄` constructed in the proof of **Theorem 3.5**
(`thm:inferz`, `maj_plan.tex:233`) for `a' ⊆ a` with `|a \ a'| = (d + 1)²`. -/
noncomputable def inferWitnessVec {n : ℕ} (d : ℕ) (a a' : Finset (Fin n)) :
    Finset (Fin n) → ℝ :=
  genRay a' a ((range (d + 2)).image fun i ↦ (d + 1) ^ 2 - i ^ 2)

/-- Core inner-product and `ℓ¹`-norm evaluation for `inferWitnessVec d a a'`. -/
private lemma inferWitnessVec_spec {n d : ℕ} (f : BooleanFunction n)
    {a a' : Finset (Fin n)} (hsub : a' ⊆ a) (hcard : #(a \ a') = (d + 1) ^ 2) :
    let γ := inferWitnessVec d a a'
    let I := (range (d + 2)).image fun i ↦ (d + 1) ^ 2 - i ^ 2
    let q := genRayPoly ((d + 1) ^ 2) I
    matM n d *ᵥ γ = 0 ∧
      0 < q.eval (((d + 1) ^ 2 : ℕ) : ℝ) ∧
      l1Norm γ ≤ (2 * (d : ℝ) + 3) * q.eval (((d + 1) ^ 2 : ℕ) : ℝ) ∧
      ∀ Z : Finset (Fin n) → ℤ,
        |dualTarget f Z ⬝ᵥ γ| =
          q.eval (((d + 1) ^ 2 : ℕ) : ℝ) * |dualTarget f Z a + inferExpr d f Z a a'| := by
  intro γ I q
  let m : ℕ := d + 1
  have hm_eq : m = d + 1 := rfl
  have hm1 : 1 ≤ m := Nat.succ_pos d
  have hI_sub : I ⊆ range (m ^ 2 + 1) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le (m ^ 2) (i ^ 2)))
  have hI_inj : Set.InjOn (fun i : ℕ ↦ m ^ 2 - i ^ 2) (range (m + 1) : Set ℕ) := by
    intro i hi j hj heq
    dsimp only at heq
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hi2 : i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left him 2
    have hj2 : j ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hjm 2
    have hsq : i ^ 2 = j ^ 2 := by omega
    nlinarith
  have hI_card : #I = d + 2 := by
    change #((range (m + 1)).image _) = m + 1
    rw [card_image_of_injOn hI_inj, card_range]
  have hker : matM n d *ᵥ γ = 0 := by
    refine matM_mulVec_genRay hsub ?_ ?_ hI_card
    · rw [hcard]; change m ≤ m ^ 2; nlinarith
    · rw [hcard]; exact hI_sub
  obtain ⟨hq_pos, hratio⟩ := sq_genRayPoly_ratio hm1
  change 0 < q.eval ((m ^ 2 : ℕ) : ℝ) at hq_pos
  have hq_vanish : ∀ t ≤ m ^ 2, t ∉ I → q.eval (t : ℝ) = 0 :=
    fun _ ht hnot ↦ eval_genRayPoly_eq_zero ht hnot
  have ha_card : m ^ 2 ≤ #a := by
    calc m ^ 2 = #(a \ a') := hcard.symm
      _ ≤ #a := card_le_card sdiff_subset
  have ha'_card : #a' = #a - m ^ 2 := by
    have hcs : #(a \ a') = #a - #a' := card_sdiff_of_subset hsub
    have hle : #a' ≤ #a := card_le_card hsub
    rw [hcard, ← hm_eq] at hcs
    omega
  have hdot : ∀ Z : Finset (Fin n) → ℤ,
      dualTarget f Z ⬝ᵥ γ =
        (-1 : ℝ) ^ #a * q.eval ((m ^ 2 : ℕ) : ℝ) *
          (dualTarget f Z a + inferExpr d f Z a a') := by
    intro Z
    have hsupp : dualTarget f Z ⬝ᵥ γ =
        ∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b),
          dualTarget f Z b * ((-1 : ℝ) ^ #b * q.eval ((#(b \ a') : ℕ) : ℝ)) := by
      rw [dotProduct]
      have h1 : ∑ b : Finset (Fin n), dualTarget f Z b * γ b =
          ∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b), dualTarget f Z b * γ b := by
        symm
        refine Finset.sum_subset (subset_univ _) fun b _ hnot ↦ ?_
        have hnb : ¬(a' ⊆ b ∧ b ⊆ a) := fun h ↦
          hnot (mem_filter.mpr ⟨mem_powerset.mpr h.2, h.1⟩)
        simp [γ, inferWitnessVec, genRay_of_not_subset _ hnb]
      rw [h1]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hba : b ⊆ a := mem_powerset.mp (mem_filter.mp hb).1
      have ha'b : a' ⊆ b := (mem_filter.mp hb).2
      have hγb : γ b = (-1 : ℝ) ^ #b * q.eval ((#(b \ a') : ℕ) : ℝ) := by
        simpa [γ, inferWitnessVec, hcard, q, I] using genRay_of_subset I ha'b hba
      rw [hγb]
    have hfib : ∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b),
          dualTarget f Z b * ((-1 : ℝ) ^ #b * q.eval ((#(b \ a') : ℕ) : ℝ)) =
        ∑ i ∈ range (m + 1),
          (-1 : ℝ) ^ (#a - i ^ 2) * q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) *
            ∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b ∧ #b = #a - i ^ 2), dualTarget f Z b := by
      have hrest : ∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b),
            dualTarget f Z b * ((-1 : ℝ) ^ #b * q.eval ((#(b \ a') : ℕ) : ℝ)) =
          ∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b ∧ #(b \ a') ∈ I),
            dualTarget f Z b * ((-1 : ℝ) ^ #b * q.eval ((#(b \ a') : ℕ) : ℝ)) := by
        symm
        refine Finset.sum_subset
          (fun b hb ↦ mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩)
          fun b hb hnot ↦ ?_
        have hba : b ⊆ a := mem_powerset.mp (mem_filter.mp hb).1
        have ha'b : a' ⊆ b := (mem_filter.mp hb).2
        have hnotI : #(b \ a') ∉ I := fun hI ↦
          hnot (mem_filter.mpr ⟨mem_powerset.mpr hba, ha'b, hI⟩)
        have hle : #(b \ a') ≤ m ^ 2 := hcard ▸ card_le_card (sdiff_subset_sdiff hba Subset.rfl)
        rw [hq_vanish _ hle hnotI, mul_zero, mul_zero]
      rw [hrest, ← Finset.sum_fiberwise_of_maps_to (g := fun b ↦ #(b \ a'))
        (fun b hb ↦ (mem_filter.mp hb).2.2), sum_image hI_inj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hi2 : i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left him 2
      have hset : ((a.powerset.filter fun b ↦ a' ⊆ b ∧ #(b \ a') ∈ I).filter
          fun b ↦ #(b \ a') = m ^ 2 - i ^ 2) =
          a.powerset.filter (fun b ↦ a' ⊆ b ∧ #b = #a - i ^ 2) := by
        ext b
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨⟨hba, ha'b, _⟩, hsd⟩
          have hb_card : #b = #a' + #(b \ a') := by
            rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset ha'b]
          exact ⟨hba, ha'b, by omega⟩
        · rintro ⟨hba, ha'b, hbc⟩
          have hsd : #(b \ a') = m ^ 2 - i ^ 2 := by
            rw [card_sdiff_of_subset ha'b]; omega
          exact ⟨⟨hba, ha'b, hsd ▸ mem_image_of_mem _ hi⟩, hsd⟩
      rw [hset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨_, ha'b, hbc⟩ := mem_filter.mp hb
      have hsd : #(b \ a') = m ^ 2 - i ^ 2 := by rw [card_sdiff_of_subset ha'b]; omega
      rw [hsd, hbc]; ring
    rw [hsupp, hfib]
    have hsplit0 : range (m + 1) = insert 0 (Icc 1 m) := by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit0, sum_insert (by simp)]
    have hterm0 : (-1 : ℝ) ^ (#a - 0 ^ 2) * q.eval (((m ^ 2 - 0 ^ 2 : ℕ) : ℝ)) *
        (∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b ∧ #b = #a - 0 ^ 2), dualTarget f Z b) =
        (-1 : ℝ) ^ #a * q.eval ((m ^ 2 : ℕ) : ℝ) * dualTarget f Z a := by
      have honly : a.powerset.filter (fun b ↦ a' ⊆ b ∧ #b = #a) = {a} := by
        ext b
        simp only [mem_filter, mem_powerset, mem_singleton]
        constructor
        · rintro ⟨hba, _, hc⟩; exact eq_of_subset_of_card_le hba hc.ge
        · rintro rfl; exact ⟨Subset.rfl, hsub, rfl⟩
      simp only [sq (0 : ℕ), mul_zero, tsub_zero, honly, sum_singleton]
    rw [hterm0, mul_add]
    refine congrArg (((-1 : ℝ) ^ #a * q.eval ((m ^ 2 : ℕ) : ℝ) * dualTarget f Z a) + ·) ?_
    dsimp only [inferExpr]
    rw [← hm_eq, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := (mem_Icc.mp hi).2
    have hi2 : i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left him 2
    have hsign_a : (-1 : ℝ) ^ (#a - i ^ 2) = (-1 : ℝ) ^ #a * (-1 : ℝ) ^ (i ^ 2) := by
      have : (-1 : ℝ) ^ #a = (-1 : ℝ) ^ (#a - i ^ 2) * (-1 : ℝ) ^ (i ^ 2) := by
        rw [← pow_add, Nat.sub_add_cancel (hi2.trans ha_card)]
      rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hch_ne : ((m ^ 2).choose (i ^ 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hi2).ne'
    have hq_ne : q.eval ((m ^ 2 : ℕ) : ℝ) ≠ 0 := hq_pos.ne'
    have hr := hratio i hi
    change ((m ^ 2).choose (i ^ 2) : ℝ) *
      ((-1 : ℝ) ^ (i ^ 2) * q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) / q.eval ((m ^ 2 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ i * 2 * ((m.choose i : ℝ) / ((m + i).choose i : ℝ)) at hr
    have hq_val : (-1 : ℝ) ^ (i ^ 2) * q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) =
        q.eval ((m ^ 2 : ℕ) : ℝ) * (-1 : ℝ) ^ i * 2 *
          ((m.choose i : ℝ) / ((d + i + 1).choose i : ℝ)) /
          ((m ^ 2).choose (i ^ 2) : ℝ) := by
      rw [show d + i + 1 = m + i by omega, eq_div_iff hch_ne]
      have hr' : ((m ^ 2).choose (i ^ 2) : ℝ) *
          ((-1 : ℝ) ^ (i ^ 2) * q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ))) =
          (-1 : ℝ) ^ i * 2 * ((m.choose i : ℝ) / ((m + i).choose i : ℝ)) *
            q.eval ((m ^ 2 : ℕ) : ℝ) :=
        (div_eq_iff hq_ne).mp (by rwa [← mul_div_assoc] at hr)
      linear_combination hr'
    rw [hsign_a, mul_assoc ((-1 : ℝ) ^ #a), hq_val, hm_eq]
    ring
  have hl1 : l1Norm γ ≤ (2 * (d : ℝ) + 3) * q.eval ((m ^ 2 : ℕ) : ℝ) := by
    have hbij : l1Norm γ = ∑ U ∈ (a \ a').powerset, |q.eval (#U : ℝ)| := by
      have h1 : l1Norm γ =
          ∑ b ∈ a.powerset.filter (fun b ↦ a' ⊆ b), |q.eval ((#(b \ a') : ℕ) : ℝ)| := by
        rw [l1Norm_eq_sum_of_support_subset γ (s := a.powerset.filter fun b ↦ a' ⊆ b)
          (fun b hnot ↦ by
            have hnb : ¬(a' ⊆ b ∧ b ⊆ a) := fun h ↦
              hnot (mem_filter.mpr ⟨mem_powerset.mpr h.2, h.1⟩)
            simp [γ, inferWitnessVec, genRay_of_not_subset _ hnb])]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hba : b ⊆ a := mem_powerset.mp (mem_filter.mp hb).1
        have ha'b : a' ⊆ b := (mem_filter.mp hb).2
        have hγb : γ b = (-1 : ℝ) ^ #b * q.eval ((#(b \ a') : ℕ) : ℝ) := by
          simpa [γ, inferWitnessVec, hcard, q, I] using genRay_of_subset I ha'b hba
        simp [hγb, abs_mul]
      rw [h1]
      refine Finset.sum_bij (fun b _ ↦ b \ a') ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro b hb
        exact mem_powerset.mpr
          (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hb).1) Subset.rfl)
      · intro b₁ h₁ b₂ h₂ heq
        rw [← union_sdiff_of_subset (mem_filter.mp h₁).2,
          ← union_sdiff_of_subset (mem_filter.mp h₂).2, heq]
      · intro U hU
        have hUD : U ⊆ a \ a' := mem_powerset.mp hU
        have hdj : Disjoint a' U := disjoint_sdiff_self_right.mono_right hUD
        exact ⟨a' ∪ U,
          mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsub (hUD.trans sdiff_subset)),
            subset_union_left⟩, union_sdiff_cancel_left hdj⟩
    have hlayers : ∑ U ∈ (a \ a').powerset, |q.eval (#U : ℝ)| =
        ∑ i ∈ range (m + 1),
          ((m ^ 2).choose (i ^ 2) : ℝ) * |q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ))| := by
      rw [sum_powerset, hcard]
      have hl : ∀ t ∈ range (m ^ 2 + 1),
          ∑ U ∈ (a \ a').powersetCard t, |q.eval (#U : ℝ)| =
            ((m ^ 2).choose t : ℝ) * |q.eval (t : ℝ)| := by
        intro t _
        have hc : ∑ U ∈ (a \ a').powersetCard t, |q.eval (#U : ℝ)| =
            ∑ _U ∈ (a \ a').powersetCard t, |q.eval (t : ℝ)| :=
          Finset.sum_congr rfl fun U hU ↦ by rw [(mem_powersetCard.mp hU).2]
        rw [hc, sum_const, card_powersetCard, hcard, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_subset hI_sub
        (fun t ht hnot ↦ by
          rw [hq_vanish t (Nat.lt_succ_iff.mp (mem_range.mp ht)) hnot, abs_zero, mul_zero]),
        sum_image hI_inj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [Nat.choose_symm (Nat.pow_le_pow_left him 2)]
    rw [hbij, hlayers]
    have hsplit0 : range (m + 1) = insert 0 (Icc 1 m) := by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit0, sum_insert (by simp)]
    simp only [sq (0 : ℕ), mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero,
      abs_of_pos hq_pos]
    have hbound : ∑ i ∈ Icc 1 m,
        ((m ^ 2).choose (i ^ 2) : ℝ) * |q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ))| ≤
        ∑ _i ∈ Icc 1 m, 2 * q.eval ((m ^ 2 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hr := congrArg abs (hratio i hi)
      change |((m ^ 2).choose (i ^ 2) : ℝ) *
        ((-1 : ℝ) ^ (i ^ 2) * q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ)) / q.eval ((m ^ 2 : ℕ) : ℝ))| =
        |(-1 : ℝ) ^ i * 2 * ((m.choose i : ℝ) / ((m + i).choose i : ℝ))| at hr
      simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hq_pos,
        show |(2 : ℝ)| = 2 by norm_num] at hr
      rw [abs_of_nonneg (Nat.cast_nonneg ((m ^ 2).choose (i ^ 2)) : (0 : ℝ) ≤ _),
        abs_of_nonneg (Nat.cast_nonneg (m.choose i) : (0 : ℝ) ≤ _),
        abs_of_nonneg (Nat.cast_nonneg ((m + i).choose i) : (0 : ℝ) ≤ _)] at hr
      have hch_le : (m.choose i : ℝ) / ((m + i).choose i : ℝ) ≤ 1 := by
        have hpos : (0 : ℝ) < ((m + i).choose i : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left i m))
        rw [div_le_one hpos]
        exact_mod_cast Nat.choose_le_choose i (Nat.le_add_right m i)
      have hle2 : ((m ^ 2).choose (i ^ 2) : ℝ) *
          (|q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ))| / q.eval ((m ^ 2 : ℕ) : ℝ)) ≤ 2 := by
        rw [hr]; linarith
      rwa [← mul_div_assoc, div_le_iff₀ hq_pos] at hle2
    have hcard_Icc : ∑ _i ∈ Icc 1 m, (2 : ℝ) * q.eval ((m ^ 2 : ℕ) : ℝ) =
        2 * (m : ℝ) * q.eval ((m ^ 2 : ℕ) : ℝ) := by
      rw [sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]; ring
    have hstep := hbound.trans_eq hcard_Icc
    calc q.eval ((m ^ 2 : ℕ) : ℝ) +
          ∑ i ∈ Icc 1 m, ((m ^ 2).choose (i ^ 2) : ℝ) * |q.eval (((m ^ 2 - i ^ 2 : ℕ) : ℝ))|
        ≤ q.eval ((m ^ 2 : ℕ) : ℝ) + 2 * (m : ℝ) * q.eval ((m ^ 2 : ℕ) : ℝ) := by linarith
      _ = (2 * (d : ℝ) + 3) * q.eval ((m ^ 2 : ℕ) : ℝ) := by
          rw [hm_eq]; push_cast; ring
  refine ⟨hker, hq_pos, hl1, fun Z ↦ ?_⟩
  rw [hdot Z, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hq_pos]

/-- **Theorem 3.5** (`thm:inferz`, `maj_plan.tex:206`): for any `n ≥ 1`, any `d` with
`(d : ℝ) < √n - 1`, `ε = 1 / (20 n)`, any Boolean function `f : {0, 1}ⁿ → {0, 1}` (including
`f = MAJORITY_n`), any `Z : 2^{[n]} → ℤ`, any `a ⊆ [n]` with `|a| ≥ (d + 1)²`, and any `a' ⊆ a`
with `|a'| = |a| - (d + 1)²`, if `|Z(a) + R_{a, a'} + f(a) / 2| > 1 / √n`, then `Z` is good. -/
public theorem isGood_of_inferExpr_gt {n d : ℕ} (hn : 1 ≤ n)
    (hd : (d : ℝ) < √(n : ℝ) - 1) (f : BooleanFunction n) (Z : Finset (Fin n) → ℤ)
    {a a' : Finset (Fin n)} (ha : (d + 1) ^ 2 ≤ #a) (hsub : a' ⊆ a)
    (ha' : #a' = #a - (d + 1) ^ 2)
    (hgt : 1 / √(n : ℝ) < |dualTarget f Z a + inferExpr d f Z a a'|) :
    IsGood n d (1 / (20 * (n : ℝ))) f Z := by
  have hsd : #(a \ a') = (d + 1) ^ 2 := by rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨hker, hq_pos, hl1, hdot⟩ := inferWitnessVec_spec f hsub hsd
  refine ⟨inferWitnessVec d a a', hker, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge1 : 1 ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h2d3 : 2 * (d : ℝ) + 3 ≤ 4 * √(n : ℝ) := by linarith
  have hε_bound : (1 / (20 * (n : ℝ))) * (2 * (d : ℝ) + 3) ≤ 1 / √(n : ℝ) := by
    have h5 : (1 / (20 * (n : ℝ))) * (4 * √(n : ℝ)) = 1 / (5 * √(n : ℝ)) := by
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp
      rw [hsq]; ring
    calc (1 / (20 * (n : ℝ))) * (2 * (d : ℝ) + 3)
        ≤ (1 / (20 * (n : ℝ))) * (4 * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2d3 (by positivity)
      _ = 1 / (5 * √(n : ℝ)) := h5
      _ ≤ 1 / √(n : ℝ) := one_div_le_one_div_of_le hsqrt_pos (by linarith)
  rw [hdot Z]
  calc (1 / (20 * (n : ℝ))) * l1Norm (inferWitnessVec d a a')
      ≤ (1 / (20 * (n : ℝ))) * ((2 * (d : ℝ) + 3) *
          (genRayPoly ((d + 1) ^ 2) ((range (d + 2)).image fun i ↦ (d + 1) ^ 2 - i ^ 2)).eval
            (((d + 1) ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = ((1 / (20 * (n : ℝ))) * (2 * (d : ℝ) + 3)) *
          (genRayPoly ((d + 1) ^ 2) ((range (d + 2)).image fun i ↦ (d + 1) ^ 2 - i ^ 2)).eval
            (((d + 1) ^ 2 : ℕ) : ℝ) := by ring
    _ ≤ (1 / √(n : ℝ)) *
          (genRayPoly ((d + 1) ^ 2) ((range (d + 2)).image fun i ↦ (d + 1) ^ 2 - i ^ 2)).eval
            (((d + 1) ^ 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hε_bound hq_pos.le
    _ < (genRayPoly ((d + 1) ^ 2) ((range (d + 2)).image fun i ↦ (d + 1) ^ 2 - i ^ 2)).eval
          (((d + 1) ^ 2 : ℕ) : ℝ) * |dualTarget f Z a + inferExpr d f Z a a'| := by
        rw [mul_comm (1 / √(n : ℝ))]
        exact mul_lt_mul_of_pos_left hgt hq_pos

/-- Uniqueness corollary in **Theorem 3.5** (`thm:inferz`, `maj_plan.tex:221–222`): for `n ≥ 5`,
fixing `Z(b)` for all strict subsets `b ⊂ a` leaves at most one integer `Z(a)` satisfying
`|Z(a) + R_{a, a'} + f(a) / 2| ≤ 1 / √n`. -/
public theorem unique_int_of_inferExpr_le {n d : ℕ} (hn : 5 ≤ n) (f : BooleanFunction n)
    {Z₁ Z₂ : Finset (Fin n) → ℤ} {a a' : Finset (Fin n)} (ha : (d + 1) ^ 2 ≤ #a)
    (hagree : ∀ b : Finset (Fin n), b ⊂ a → Z₁ b = Z₂ b)
    (h₁ : |dualTarget f Z₁ a + inferExpr d f Z₁ a a'| ≤ 1 / √(n : ℝ))
    (h₂ : |dualTarget f Z₂ a + inferExpr d f Z₂ a a'| ≤ 1 / √(n : ℝ)) :
    Z₁ a = Z₂ a := by
  have hd_pos : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
  have ha_pos : 1 ≤ #a := hd_pos.trans ha
  have hR : inferExpr d f Z₁ a a' = inferExpr d f Z₂ a a' := by
    simp only [inferExpr]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hi2 : 1 ≤ i ^ 2 := by nlinarith
    congr 2
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨hba, _, hbc⟩ := mem_filter.mp hb
    have hss : b ⊂ a := Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp hba, fun heq ↦ by subst heq; omega⟩
    exact dualTarget_congr f (hagree b hss)
  have hsqrt_gt2 : (2 : ℝ) < √(n : ℝ) := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 4 < n by omega))
  have hhalf : 1 / √(n : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt2
  have hdiff : |((Z₁ a - Z₂ a : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(Z₁ a : ℝ) - (Z₂ a : ℝ)|
        = |(dualTarget f Z₁ a + inferExpr d f Z₁ a a') -
            (dualTarget f Z₂ a + inferExpr d f Z₂ a a')| := by
          rw [hR, add_sub_add_right_eq_sub, dualTarget_sub_dualTarget]
      _ ≤ |dualTarget f Z₁ a + inferExpr d f Z₁ a a'| +
            |dualTarget f Z₂ a + inferExpr d f Z₂ a a'| := abs_sub _ _
      _ ≤ 1 / √(n : ℝ) + 1 / √(n : ℝ) := add_le_add h₁ h₂
      _ < 1 := by linarith
  have hint : |Z₁ a - Z₂ a| < 1 := by exact_mod_cast hdiff
  rw [abs_lt] at hint
  omega

/-- **Theorem 3.4** (unlabeled, `maj_plan.tex:200–202`): for any `n ≥ 1`, any `d` with
`(d : ℝ) < √n - 1`, `ε = 1 / (20 n)`, any Boolean function `f : {0, 1}ⁿ → {0, 1}`, and any
`a ⊆ [n]` with `|a| ≥ (d + 1)²`, `a` has an `ε`-isolator `γ ∈ ker M(n, d)`. -/
public theorem exists_isolator_of_sq_le_card {n d : ℕ} (hn : 1 ≤ n)
    (hd : (d : ℝ) < √(n : ℝ) - 1) (f : BooleanFunction n)
    {a : Finset (Fin n)} (ha : (d + 1) ^ 2 ≤ #a) :
    ∃ γ : Finset (Fin n) → ℝ, IsIsolator n d (1 / (20 * (n : ℝ))) f a γ := by
  obtain ⟨a', hsub, ha'⟩ := exists_subset_card_eq (show #a - (d + 1) ^ 2 ≤ #a from Nat.sub_le _ _)
  have hsd : #(a \ a') = (d + 1) ^ 2 := by rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨hker, hq_pos, hl1, hdot⟩ := inferWitnessVec_spec f hsub hsd
  refine ⟨inferWitnessVec d a a', hker, fun Z₁ Z₂ hagree h₁ h₂ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_ge1 : 1 ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hratio_lt : (1 / (20 * (n : ℝ))) * (2 * (d : ℝ) + 3) < 1 / 2 := by
    have h2d3 : 2 * (d : ℝ) + 3 ≤ 4 * √(n : ℝ) := by linarith
    have h5 : (1 / (20 * (n : ℝ))) * (4 * √(n : ℝ)) = 1 / (5 * √(n : ℝ)) := by
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp
      rw [hsq]; ring
    calc (1 / (20 * (n : ℝ))) * (2 * (d : ℝ) + 3)
        ≤ (1 / (20 * (n : ℝ))) * (4 * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2d3 (by positivity)
      _ = 1 / (5 * √(n : ℝ)) := h5
      _ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hbound : ∀ Z, |dualTarget f Z ⬝ᵥ inferWitnessVec d a a'| ≤
      (1 / (20 * (n : ℝ))) * l1Norm (inferWitnessVec d a a') →
      |dualTarget f Z a + inferExpr d f Z a a'| < 1 / 2 := by
    intro Z hZ
    rw [hdot Z] at hZ
    have hle := hZ.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))
    rw [← mul_assoc, mul_comm _ ((genRayPoly _ _).eval _)] at hle
    exact (le_of_mul_le_mul_left hle hq_pos).trans_lt hratio_lt
  have hb₁ := hbound Z₁ h₁
  have hb₂ := hbound Z₂ h₂
  have ha_pos : 1 ≤ #a := (Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)).trans ha
  have hR : inferExpr d f Z₁ a a' = inferExpr d f Z₂ a a' := by
    simp only [inferExpr]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ge : 1 ≤ i := (mem_Icc.mp hi).1
    have hi2 : 1 ≤ i ^ 2 := by nlinarith
    congr 2
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨hba, _, hbc⟩ := mem_filter.mp hb
    have hss : b ⊂ a := Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp hba, fun heq ↦ by subst heq; omega⟩
    exact dualTarget_congr f (hagree b hss)
  have hdiff : |((Z₁ a - Z₂ a : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(Z₁ a : ℝ) - (Z₂ a : ℝ)|
        = |(dualTarget f Z₁ a + inferExpr d f Z₁ a a') -
            (dualTarget f Z₂ a + inferExpr d f Z₂ a a')| := by
          rw [hR, add_sub_add_right_eq_sub, dualTarget_sub_dualTarget]
      _ ≤ |dualTarget f Z₁ a + inferExpr d f Z₁ a a'| +
            |dualTarget f Z₂ a + inferExpr d f Z₂ a a'| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hb₁ hb₂
      _ = 1 := by norm_num
  have hint : |Z₁ a - Z₂ a| < 1 := by exact_mod_cast hdiff
  rw [abs_lt] at hint
  omega

/-! ### Construction 3 (`cons:orthvec`) and Lemma 3.6 (`lem:orthvec`) -/

/-- The `i`-th paired subset `{i, d + 1 + i} ⊆ Fin n` for `i : Fin (d + 1)` when
`2 * (d + 1) ≤ n` (`cons:orthvec`, `maj_plan.tex:316`). -/
def orthPair {n d : ℕ} (hd : 2 * (d + 1) ≤ n) (i : Fin (d + 1)) : Finset (Fin n) :=
  {⟨i.1, by omega⟩, ⟨d + 1 + i.1, by omega⟩}

/-- **Construction 3** (`cons:orthvec`, `maj_plan.tex:310`): for `d < ⌊n / 2⌋` (equivalently
`2 * (d + 1) ≤ n`) and `d < k < n - d`, sets `γ_T = (-1)^{|T ∩ [d + 1]|}` when `|T| = k` and `T`
meets each pair `{i, d + 1 + i}` (`0 ≤ i ≤ d`) in exactly one element, and `γ_T = 0` otherwise. -/
def orthVec {n d : ℕ} (hd : 2 * (d + 1) ≤ n) (k : ℕ) : Finset (Fin n) → ℝ :=
  let firstBlock : Finset (Fin n) := univ.filter fun j : Fin n ↦ (j : ℕ) < d + 1
  fun T ↦
    if #T = k ∧ ∀ i : Fin (d + 1), #(T ∩ orthPair hd i) = 1 then
      (-1 : ℝ) ^ #(T ∩ firstBlock)
    else 0

/-- **Lemma 3.6** (`lem:orthvec`, `maj_plan.tex:328`): for any `n, d, k` with `d < k` and
`k < n - d` (which implies `2 * (d + 1) ≤ n`, i.e., `d < ⌊n / 2⌋`), Construction 3 produces a
vector `orthVec hd k ∈ ker M(n, d)`. -/
public theorem matM_mulVec_orthVec {n d k : ℕ} (hdk : d < k) (hkn : k < n - d) :
    matM n d *ᵥ orthVec (show 2 * (d + 1) ≤ n by omega) k = 0 := by
  have hd : 2 * (d + 1) ≤ n := by omega
  let firstBlock : Finset (Fin n) := univ.filter fun j : Fin n ↦ (j : ℕ) < d + 1
  ext ⟨S, hSd⟩
  rw [inclusionMatrix_mulVec_apply, Pi.zero_apply]
  by_cases hdisj_ex : ∃ i₀ : Fin (d + 1), Disjoint S (orthPair hd i₀)
  · obtain ⟨i₀, hdisj⟩ := hdisj_ex
    let a : Fin n := ⟨i₀.1, by omega⟩
    let b : Fin n := ⟨d + 1 + i₀.1, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by simp [a, b])
    have haS : a ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp [orthPair, a])
    have hbS : b ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp [orthPair, b])
    let σ : Equiv.Perm (Fin n) := Equiv.swap a b
    have hσ_symm : σ.symm = Equiv.swap a b := Equiv.symm_swap a b
    let flip : Finset (Fin n) → Finset (Fin n) := fun T ↦ T.map σ.toEmbedding
    have hflip_invol : ∀ T, flip (flip T) = T := fun T ↦ by ext x; simp [flip, σ]
    have hflip_card : ∀ T, #(flip T) = #T := fun T ↦ card_map _
    have hflip_sub : ∀ T, S ⊆ flip T ↔ S ⊆ T := by
      intro T
      constructor <;> intro h x hx
      · have hxab : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne
          (fun h' ↦ haS (h' ▸ hx)) (fun h' ↦ hbS (h' ▸ hx))
        have hmem : x ∈ flip T := h hx
        rw [mem_map_equiv, hσ_symm, hxab] at hmem
        exact hmem
      · have hxab : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne
          (fun h' ↦ haS (h' ▸ hx)) (fun h' ↦ hbS (h' ▸ hx))
        rw [mem_map_equiv, hσ_symm, hxab]
        exact h hx
    have hflip_pair : ∀ T (i : Fin (d + 1)),
        #(flip T ∩ orthPair hd i) = #(T ∩ orthPair hd i) := by
      intro T i
      have hpair_inv : (orthPair hd i).map σ.toEmbedding = orthPair hd i := by
        by_cases hi : i = i₀
        · subst hi
          ext x
          simp only [orthPair, mem_map_equiv, hσ_symm, mem_insert, mem_singleton]
          change Equiv.swap a b x = a ∨ Equiv.swap a b x = b ↔ x = a ∨ x = b
          by_cases hxa : x = a
          · subst hxa; simp [hab.symm]
          · by_cases hxb : x = b
            · subst hxb; simp [hab]
            · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]
        · have hine : i.1 ≠ i₀.1 := Fin.val_ne_of_ne hi
          ext x
          simp only [orthPair, mem_map_equiv, hσ_symm, mem_insert, mem_singleton]
          have h1 : (⟨i.1, by omega⟩ : Fin n) ≠ a := Fin.ne_of_val_ne (by simp [a, hine])
          have h2 : (⟨i.1, by omega⟩ : Fin n) ≠ b := Fin.ne_of_val_ne (by simp [b]; omega)
          have h3 : (⟨d + 1 + i.1, by omega⟩ : Fin n) ≠ a := Fin.ne_of_val_ne (by simp [a]; omega)
          have h4 : (⟨d + 1 + i.1, by omega⟩ : Fin n) ≠ b := Fin.ne_of_val_ne (by simp [b, hine])
          constructor <;> rintro (heq | heq)
          · left
            have hsw := congrArg (Equiv.swap a b) heq
            simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hsw
          · right
            have hsw := congrArg (Equiv.swap a b) heq
            simpa [Equiv.swap_apply_of_ne_of_ne h3 h4] using hsw
          · subst heq; left; exact Equiv.swap_apply_of_ne_of_ne h1 h2
          · subst heq; right; exact Equiv.swap_apply_of_ne_of_ne h3 h4
      conv_lhs => rw [← hpair_inv, ← map_inter, card_map]
    refine Finset.sum_involution (fun T _ ↦ flip T) ?_ ?_ (fun _ _ ↦ mem_univ _)
      (fun T _ ↦ hflip_invol T)
    · intro T _
      simp only [hflip_sub T]
      by_cases hST : S ⊆ T
      · simp only [hST, ↓reduceIte, one_mul, orthVec, hflip_card, hflip_pair]
        split_ifs with hcond
        · have h1 : #(T ∩ {a, b}) = 1 := hcond.2 i₀
          have hxor : (a ∈ T ∧ b ∉ T) ∨ (a ∉ T ∧ b ∈ T) := by
            by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
            · have heq : T ∩ {a, b} = {a, b} := inter_eq_right.mpr fun x hx ↦ by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              rw [heq, card_pair hab] at h1; omega
            · exact Or.inl ⟨haT, hbT⟩
            · exact Or.inr ⟨haT, hbT⟩
            · have heq : T ∩ {a, b} = ∅ := by
                ext x
                simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
                rintro hx (rfl | rfl); exacts [haT hx, hbT hx]
              rw [heq, card_empty] at h1; omega
          have ha_fb : a ∈ firstBlock := mem_filter.mpr ⟨mem_univ a, i₀.2⟩
          have hb_fb : b ∉ firstBlock := by
            simp only [firstBlock, b, mem_filter, mem_univ, true_and]; omega
          change (-1 : ℝ) ^ #(T ∩ firstBlock) + (-1 : ℝ) ^ #(flip T ∩ firstBlock) = 0
          rcases hxor with ⟨haT, hbT⟩ | ⟨haT, hbT⟩
          · have hfb : flip T ∩ firstBlock = (T ∩ firstBlock).erase a := by
              ext x
              simp only [flip, mem_inter, mem_map_equiv, hσ_symm, mem_erase]
              by_cases hxa : x = a
              · subst hxa; simp [hbT]
              · have hxb : x ∈ firstBlock → x ≠ b := fun h h' ↦ hb_fb (h' ▸ h)
                constructor
                · rintro ⟨hxT, hxf⟩
                  rw [Equiv.swap_apply_of_ne_of_ne hxa (hxb hxf)] at hxT
                  exact ⟨hxa, hxT, hxf⟩
                · rintro ⟨_, hxT, hxf⟩
                  rw [Equiv.swap_apply_of_ne_of_ne hxa (hxb hxf)]
                  exact ⟨hxT, hxf⟩
            have ha_in : a ∈ T ∩ firstBlock := mem_inter.mpr ⟨haT, ha_fb⟩
            have hc : #(T ∩ firstBlock) = #((T ∩ firstBlock).erase a) + 1 :=
              (card_erase_add_one ha_in).symm
            rw [hfb, hc, pow_succ]; ring
          · have hfb : flip T ∩ firstBlock = insert a (T ∩ firstBlock) := by
              ext x
              simp only [flip, mem_inter, mem_map_equiv, hσ_symm, mem_insert]
              by_cases hxa : x = a
              · subst hxa; simp [hbT, ha_fb]
              · constructor
                · rintro ⟨hxT, hxf⟩
                  have hxb : x ≠ b := fun h' ↦ hb_fb (h' ▸ hxf)
                  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hxT
                  exact Or.inr ⟨hxT, hxf⟩
                · rintro (rfl | ⟨hxT, hxf⟩)
                  · exact absurd rfl hxa
                  · have hxb : x ≠ b := fun h' ↦ hb_fb (h' ▸ hxf)
                    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
                    exact ⟨hxT, hxf⟩
            have ha_not : a ∉ T ∩ firstBlock := fun h ↦ haT (mem_inter.mp h).1
            rw [hfb, card_insert_of_notMem ha_not, pow_succ]; ring
        · ring
      · simp [hST]
    · intro T _ hne hfp
      have hST : S ⊆ T := by by_contra h; simp [h] at hne
      have hcond : #T = k ∧ ∀ i : Fin (d + 1), #(T ∩ orthPair hd i) = 1 := by
        by_contra h; simp [hST, orthVec, h] at hne
      have h1 : #(T ∩ {a, b}) = 1 := hcond.2 i₀
      have hiff : a ∈ T ↔ b ∈ T := by
        constructor <;> intro h
        · have : a ∈ flip T := by rwa [hfp]
          rw [mem_map_equiv, hσ_symm] at this; simpa using this
        · have : b ∈ flip T := by rwa [hfp]
          rw [mem_map_equiv, hσ_symm] at this; simpa using this
      by_cases haT : a ∈ T
      · have hbT : b ∈ T := hiff.mp haT
        have heq : T ∩ {a, b} = {a, b} := inter_eq_right.mpr fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [heq, card_pair hab] at h1; omega
      · have hbT : b ∉ T := fun h ↦ haT (hiff.mpr h)
        have heq : T ∩ {a, b} = ∅ := by
          ext x
          simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro hx (rfl | rfl); exacts [haT hx, hbT hx]
        rw [heq, card_empty] at h1; omega
  · push Not at hdisj_ex
    have hpd : Set.PairwiseDisjoint (Set.univ : Set (Fin (d + 1))) (orthPair hd) := by
      intro i _ j _ hij
      have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      change Disjoint (orthPair hd i) (orthPair hd j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [orthPair, mem_insert, mem_singleton] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with heq | heq <;>
        have := congrArg Fin.val heq <;> simp at this <;> omega
    have hge : d + 1 ≤ #S := by
      calc d + 1 = ∑ _i : Fin (d + 1), 1 := by simp
        _ ≤ ∑ i : Fin (d + 1), #(S ∩ orthPair hd i) := Finset.sum_le_sum fun i _ ↦ by
            obtain ⟨x, hxS, hxp⟩ := Finset.not_disjoint_iff.mp (hdisj_ex i)
            exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxS, hxp⟩⟩
        _ = #(univ.biUnion fun i ↦ S ∩ orthPair hd i) :=
            (card_biUnion (fun i _ j _ hij ↦
              (hpd (Set.mem_univ i) (Set.mem_univ j) hij).mono
                inter_subset_right inter_subset_right)).symm
        _ ≤ #S := card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_left)
    omega

/-- Non-degeneracy of Construction 3 (`cons:orthvec`, `maj_plan.tex:310`): for every
`d < k < n - d`, `orthVec` is nonzero (its support is nonempty with `±1` entries). -/
public theorem orthVec_ne_zero {n d k : ℕ} (hdk : d < k) (hkn : k < n - d) :
    orthVec (show 2 * (d + 1) ≤ n by omega) k ≠ 0 := by
  have hd : 2 * (d + 1) ≤ n := by omega
  let T : Finset (Fin n) := univ.filter fun j : Fin n ↦
    (j : ℕ) < d + 1 ∨ (2 * (d + 1) ≤ (j : ℕ) ∧ (j : ℕ) < d + 1 + k)
  have hT_card : #T = k := by
    let T₁ : Finset (Fin n) := univ.filter fun j : Fin n ↦ (j : ℕ) < d + 1
    let T₂ : Finset (Fin n) := univ.filter fun j : Fin n ↦
      2 * (d + 1) ≤ (j : ℕ) ∧ (j : ℕ) < d + 1 + k
    have hunion : T = T₁ ∪ T₂ := by ext j; simp [T, T₁, T₂]
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [T₁, T₂, mem_filter] at h1 h2; omega
    have hc1 : #T₁ = d + 1 := by
      have heq : T₁ = (range (d + 1)).attach.map
          ⟨fun r ↦ ⟨r.1, by have := mem_range.mp r.2; omega⟩,
            fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext j
        simp only [T₁, mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists,
          mem_range]
        exact ⟨fun h ↦ ⟨j.1, h, rfl⟩, fun ⟨r, hr, hrj⟩ ↦ hrj ▸ hr⟩
      rw [heq, card_map, card_attach, card_range]
    have hc2 : #T₂ = k - (d + 1) := by
      have heq : T₂ = (Ico (2 * (d + 1)) (d + 1 + k)).attach.map
          ⟨fun r ↦ ⟨r.1, by have := mem_Ico.mp r.2; omega⟩,
            fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext j
        simp only [T₂, mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists,
          mem_Ico]
        exact ⟨fun h ↦ ⟨j.1, h, rfl⟩, fun ⟨r, hr, hrj⟩ ↦ hrj ▸ hr⟩
      rw [heq, card_map, card_attach, Nat.card_Ico]; omega
    rw [hunion, card_union_of_disjoint hdisj, hc1, hc2]; omega
  have hT_pair : ∀ i : Fin (d + 1), #(T ∩ orthPair hd i) = 1 := by
    intro i
    have heq : T ∩ orthPair hd i = {⟨i.1, by omega⟩} := by
      ext x
      simp only [T, orthPair, mem_inter, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · simp at hx; omega
      · rintro rfl; exact ⟨Or.inl i.2, Or.inl rfl⟩
    rw [heq, card_singleton]
  intro h0
  have hT0 : orthVec hd k T = 0 := congrFun h0 T
  unfold orthVec at hT0
  split_ifs at hT0 with hcond
  · exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0) hT0
  · exact absurd ⟨hT_card, hT_pair⟩ hcond

end Papers.arxiv_2607_12346
