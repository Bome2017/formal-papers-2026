module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Mingyu Liu, "Refinements of
   Alon-Babai-Suzuki-type intersection theorems via non-shadows and binomial support",
   arXiv:2603.10309, https://arxiv.org/abs/2603.10309. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10309.Defs

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multilevel Non-Shadow Alon–Babai–Suzuki Theorems

Multilevel non-shadow refinements of the Alon–Babai–Suzuki nonuniform restricted-intersection
theorem over $\mathbb{R}$ and over $\mathbb{F}_p$ from Jiangdong Ai and Mingyu Liu, *Refinements of
Alon–Babai–Suzuki-type intersection theorems via non-shadows and binomial support*
(`arXiv:2603.10309`).

## Main declarations

* `Papers.«arxiv-2603.10309».linearIndependent_subsetMonomial_mul`,
  `Papers.«arxiv-2603.10309».linearIndependent_subsetMonomial_mul_real`,
  `Papers.«arxiv-2603.10309».linearIndependent_subsetMonomial_mul_adjoin`,
  `Papers.«arxiv-2603.10309».linearIndependent_subsetMonomial_mul_adjoin_real`.
* `Papers.«arxiv-2603.10309».absInterPoly`, `Papers.«arxiv-2603.10309».absFilterPoly`,
  `Papers.«arxiv-2603.10309».absInterPoly_triangular`,
  `Papers.«arxiv-2603.10309».linearIndependent_absInterPoly_of_mono`,
  `Papers.«arxiv-2603.10309».linearIndependent_absInterPoly`,
  `Papers.«arxiv-2603.10309».linearIndependent_subsetMonomial_mul_absFilterPoly`,
  `Papers.«arxiv-2603.10309».linearIndependent_threeBlock_adjoin`,
  `Papers.«arxiv-2603.10309».linearIndependent_absThreeBlock_real`.
* `Papers.«arxiv-2603.10309».card_add_sum_nonShadow_le_absBound`,
  `Papers.«arxiv-2603.10309».card_le_sum_levelShadow`,
  `Papers.«arxiv-2603.10309».card_add_sum_nonShadow_le_absBound_iff`,
  `Papers.«arxiv-2603.10309».card_le_absBound`,
  `Papers.«arxiv-2603.10309».sharpness_multilevel_nonShadow`,
  `Papers.«arxiv-2603.10309».sum_nonShadow_le_of_le_add`,
  `Papers.«arxiv-2603.10309».nonShadow_eq_empty_of_card_eq_absBound`.
* `Papers.«arxiv-2603.10309».card_add_sum_nonShadow_le_absBound_mod`,
  `Papers.«arxiv-2603.10309».card_le_sum_levelShadow_mod`,
  `Papers.«arxiv-2603.10309».card_mem_image_zmod_iff`,
  `Papers.«arxiv-2603.10309».isModIntersectingOf_image_natCast_iff`.

## Source correspondence

From `new.tex` (`arXiv:2603.10309`):

- `\label{thm:ABS}` (`new.tex:85-92`) and `\label{thm:main}` (`new.tex:114-123`, `334-350`):
  `card_le_absBound`, `card_add_sum_nonShadow_le_absBound`, `card_le_sum_levelShadow`,
  `card_add_sum_nonShadow_le_absBound_iff`.
- Sharpness and extremality (`new.tex:124-137`, `new.tex:654-658`):
  `sharpness_multilevel_nonShadow`, `sharpness_multilevel_nonShadow_fin5`,
  `sum_nonShadow_le_of_le_add`, `nonShadow_eq_empty_of_card_eq_absBound`.
- `\label{lem:ABS21}` (`new.tex:212-215`) and `\label{lem:adjoin}` (`new.tex:219-251`):
  `linearIndependent_subsetMonomial_mul`, `linearIndependent_subsetMonomial_mul_real`,
  `linearIndependent_subsetMonomial_mul_adjoin`, `linearIndependent_subsetMonomial_mul_adjoin_real`.
- `\label{clm:triangular}`, `\label{clm:filter}`, `\label{clm:lindep}` (`new.tex:259-333`):
  `absInterPoly`, `absFilterPoly`, `absInterPoly_triangular`,
  `linearIndependent_subsetMonomial_mul_absFilterPoly`, `linearIndependent_absThreeBlock_real`.
- Modular multilevel non-shadow theorem (`new.tex:356-474`): `card_mem_image_zmod_iff`,
  `isModIntersectingOf_image_natCast_iff`, `card_add_sum_nonShadow_le_absBound_mod`,
  `card_le_sum_levelShadow_mod`.
-/

public section

namespace Papers.arxiv_2603_10309

open Finset

/-! ### 1. Subset-Monomial Multiplication and Non-Shadow Adjoining -/

section AdjoinLemmas

variable {α : Type*} [DecidableEq α]

private lemma eq_zero_of_forall_card_le_eval_eq_zero {𝕜 : Type*} [Field 𝕜] [Fintype α] {t : ℕ}
    {f : Finset α → 𝕜} (hf : ∀ I : Finset α, #I ≤ t → f I ≠ 0)
    {c : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)) → 𝕜}
    (hc : ∀ S : Finset α, #S ≤ t →
      ∑ I : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)),
        c I * (subsetMonomial 𝕜 I.1 S * f S) = 0) :
    ∀ I, c I = 0 := by
  have key : ∀ n : ℕ,
      ∀ I : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)), #I.1 = n → c I = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I₀ hI₀
      have hI₀_le : #I₀.1 ≤ t := (mem_filter.mp I₀.2).2
      have heval := hc I₀.1 hI₀_le
      rw [sum_eq_single I₀] at heval
      · simp only [subsetMonomial_apply, Subset.rfl, ↓reduceIte, one_mul] at heval
        exact (mul_eq_zero.mp heval).resolve_right (hf I₀.1 hI₀_le)
      · intro I _ hne
        by_cases hsub : I.1 ⊆ I₀.1
        · have hssub : I.1 ⊂ I₀.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne (Subtype.ext h)⟩
          rw [ih #I.1 (hI₀ ▸ card_lt_card hssub) I rfl, zero_mul]
        · simp [subsetMonomial_apply, hsub]
      · exact fun hmem ↦ absurd (mem_univ I₀) hmem
  exact fun I ↦ key #I.1 I rfl

/-- Over any field $\mathbb{k}$, if $f(I) \neq 0$ for all $|I| \le t$, then $\{x_I f : |I| \le t\}$
is linearly independent. -/
theorem linearIndependent_subsetMonomial_mul {𝕜 : Type*} [Field 𝕜] [Fintype α] {t : ℕ}
    {f : Finset α → 𝕜} (hf : ∀ I : Finset α, #I ≤ t → f I ≠ 0) :
    LinearIndependent 𝕜
      (fun I : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)) ↦ subsetMonomial 𝕜 I.1 * f) := by
  rw [Fintype.linearIndependent_iff]
  exact fun _ hc ↦ eq_zero_of_forall_card_le_eval_eq_zero hf fun S _ ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply] using congr_fun hc S

/-- Real specialization: if $f(I) \neq 0$ for all $|I| \le t$, then $\{x_I f : |I| \le t\}$ is
linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_subsetMonomial_mul_real [Fintype α] {t : ℕ} {f : Finset α → ℝ}
    (hf : ∀ I : Finset α, #I ≤ t → f I ≠ 0) :
    LinearIndependent ℝ
      (fun I : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)) ↦ subsetMonomial ℝ I.1 * f) :=
  linearIndependent_subsetMonomial_mul hf

end AdjoinLemmas

private lemma exists_card_mono_equiv_aux {α : Type*} :
    ∀ (m : ℕ) (𝓕 : Finset (Finset α)), #𝓕 = m →
      ∃ e : Fin m ≃ ↥𝓕, ∀ j i : Fin m, j < i → #(e j).1 ≤ #(e i).1
  | 0, 𝓕, hm => by
      obtain rfl := card_eq_zero.mp hm
      exact ⟨Equiv.equivOfIsEmpty (Fin 0) ↥(∅ : Finset (Finset α)), fun j ↦ Fin.elim0 j⟩
  | k + 1, 𝓕, hm => by
      classical
      obtain ⟨M, hM_mem, hM_max⟩ := 𝓕.exists_max_image Finset.card (card_pos.mp (hm ▸ k.succ_pos))
      have hcard' : #(𝓕.erase M) = k := by rw [card_erase_of_mem hM_mem, hm, Nat.add_sub_cancel]
      obtain ⟨e', he'⟩ := exists_card_mono_equiv_aux k (𝓕.erase M) hcard'
      let g : Fin (k + 1) → ↥𝓕 :=
        Fin.lastCases ⟨M, hM_mem⟩ fun j ↦ ⟨(e' j).1, mem_of_mem_erase (e' j).2⟩
      have hg_inj : Function.Injective g := fun a b hab ↦ by
        rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
        · exact congr_arg Fin.castSucc
            (e'.injective (Subtype.ext (by simpa [g] using congr_arg Subtype.val hab)))
        · exact absurd (by simpa [g] using congr_arg Subtype.val hab) (ne_of_mem_erase (e' i).2)
        · exact absurd (by simpa [g] using (congr_arg Subtype.val hab).symm)
            (ne_of_mem_erase (e' j).2)
        · rfl
      have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_coe, hm]⟩
      refine ⟨Equiv.ofBijective g hg_bij, fun j i hji ↦ ?_⟩
      simp only [Equiv.ofBijective_apply]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · simpa [g] using he' j' i' (Fin.castSucc_lt_castSucc_iff.mp hji)
        · exact absurd hji (not_lt_of_ge (Fin.le_last i'.castSucc))
      · simpa [g] using hM_max (g j).1 (g j).2

/-- Every finite set family $\mathcal{F}$ admits a cardinality-nondecreasing enumeration
$e : \mathrm{Fin}\ |\mathcal{F}| \simeq \mathcal{F}$ satisfying $|e(j)| \le |e(i)|$ for $j < i$. -/
theorem exists_card_mono_equiv {α : Type*} (𝓕 : Finset (Finset α)) :
    ∃ e : Fin #𝓕 ≃ ↥𝓕, ∀ j i : Fin #𝓕, j < i → #(e j).1 ≤ #(e i).1 :=
  exists_card_mono_equiv_aux #𝓕 𝓕 rfl

section AdjoinLemmas2

variable {α : Type*} [DecidableEq α]

/-- Over any field $\mathbb{k}$, if $f(I) \neq 0$ for all $|I| \le t$ and $|J| > t$ for all
$J \in \mathcal{J}$, then $\{x_I f : |I| \le t\} \cup \{x_J : J \in \mathcal{J}\}$ is linearly
independent. -/
theorem linearIndependent_subsetMonomial_mul_adjoin {𝕜 : Type*} [Field 𝕜] [Fintype α] {t : ℕ}
    {f : Finset α → 𝕜} (hf : ∀ I : Finset α, #I ≤ t → f I ≠ 0)
    {𝓙 : Finset (Finset α)} (h𝓙 : ∀ J ∈ 𝓙, t < #J) :
    LinearIndependent 𝕜
      (Sum.elim
        (fun I : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)) ↦ subsetMonomial 𝕜 I.1 * f)
        (fun J : ↥𝓙 ↦ subsetMonomial 𝕜 J.1)) := by
  let ℐ : Finset (Finset α) := {I : Finset α | #I ≤ t}
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_left : ∀ I : ↥ℐ, c (Sum.inl I) = 0 := by
    refine eq_zero_of_forall_card_le_eval_eq_zero hf fun S hS ↦ ?_
    have heval : (∑ I : ↥ℐ, c (Sum.inl I) * (subsetMonomial 𝕜 I.1 S * f S)) +
        (∑ J : ↥𝓙, c (Sum.inr J) * subsetMonomial 𝕜 J.1 S) = 0 := by
      simpa [ℐ, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Fintype.sum_sum_type] using
        congr_fun hc S
    have hright : ∑ J : ↥𝓙, c (Sum.inr J) * subsetMonomial 𝕜 J.1 S = 0 :=
      sum_eq_zero fun J _ ↦ by
        have hnsub : ¬ J.1 ⊆ S := fun h ↦ not_lt_of_ge ((card_le_card h).trans hS) (h𝓙 J.1 J.2)
        simp [subsetMonomial_apply, hnsub]
    rwa [hright, add_zero] at heval
  obtain ⟨e, he_mono⟩ := exists_card_mono_equiv 𝓙
  have hc_right : ∀ n : ℕ, ∀ a : Fin #𝓙, a.1 = n → c (Sum.inr (e a)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha
      have heval : (∑ I : ↥ℐ, c (Sum.inl I) * (subsetMonomial 𝕜 I.1 (e a).1 * f (e a).1)) +
          (∑ J : ↥𝓙, c (Sum.inr J) * subsetMonomial 𝕜 J.1 (e a).1) = 0 := by
        simpa [ℐ, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Fintype.sum_sum_type] using
          congr_fun hc (e a).1
      have hleft : ∑ I : ↥ℐ, c (Sum.inl I) * (subsetMonomial 𝕜 I.1 (e a).1 * f (e a).1) = 0 :=
        sum_eq_zero fun I _ ↦ by rw [hc_left I, zero_mul]
      rw [hleft, zero_add, ← e.sum_comp, sum_eq_single a] at heval
      · simpa [subsetMonomial_apply] using heval
      · intro b _ hba
        rcases lt_trichotomy b a with hlt | rfl | hgt
        · rw [ih b.1 (ha ▸ hlt) b rfl, zero_mul]
        · exact absurd rfl hba
        · have hnsub : ¬ (e b).1 ⊆ (e a).1 := fun hsub ↦
            hba (e.injective (Subtype.ext (eq_of_subset_of_card_le hsub (he_mono a b hgt))))
          simp [subsetMonomial_apply, hnsub]
      · exact fun hmem ↦ absurd (mem_univ a) hmem
  rintro (I | J)
  · exact hc_left I
  · simpa using hc_right (e.symm J).1 (e.symm J) rfl

/-- Real specialization: if $f(I) \neq 0$ for all $|I| \le t$ and $|J| > t$ for all
$J \in \mathcal{J}$, then $\{x_I f : |I| \le t\} \cup \{x_J : J \in \mathcal{J}\}$ is linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_subsetMonomial_mul_adjoin_real [Fintype α] {t : ℕ} {f : Finset α → ℝ}
    (hf : ∀ I : Finset α, #I ≤ t → f I ≠ 0) {𝓙 : Finset (Finset α)} (h𝓙 : ∀ J ∈ 𝓙, t < #J) :
    LinearIndependent ℝ
      (Sum.elim
        (fun I : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)) ↦ subsetMonomial ℝ I.1 * f)
        (fun J : ↥𝓙 ↦ subsetMonomial ℝ J.1)) :=
  linearIndependent_subsetMonomial_mul_adjoin hf h𝓙

end AdjoinLemmas2

/-! ### 2. ABS Polynomials and Triangular, Filter, and Three-Block Independence -/

section ABSPolynomials

/-- The Alon–Babai–Suzuki intersection polynomial
$f_A(S) = \prod_{\ell \in L,\, \ell < |A|} (|A \cap S| - \ell)$. -/
def absInterPoly (𝕜 : Type*) [CommRing 𝕜] {α : Type*} [DecidableEq α]
    (L : Finset ℕ) (A : Finset α) : Finset α → 𝕜 :=
  fun S ↦ ∏ l ∈ L.filter (· < #A), ((#(A ∩ S) : 𝕜) - (l : 𝕜))

/-- Definitional unfolding of `absInterPoly`. -/
theorem absInterPoly_def (𝕜 : Type*) [CommRing 𝕜] {α : Type*} [DecidableEq α]
    (L : Finset ℕ) (A : Finset α) :
    absInterPoly 𝕜 L A = fun S ↦ ∏ l ∈ L.filter (· < #A), ((#(A ∩ S) : 𝕜) - (l : 𝕜)) := by rfl

@[simp, grind =]
theorem absInterPoly_apply (𝕜 : Type*) [CommRing 𝕜] {α : Type*} [DecidableEq α]
    (L : Finset ℕ) (A S : Finset α) :
    absInterPoly 𝕜 L A S = ∏ l ∈ L.filter (· < #A), ((#(A ∩ S) : 𝕜) - (l : 𝕜)) := by rfl

/-- The Alon–Babai–Suzuki cardinality filter polynomial $g_K(S) = \prod_{k \in K} (|S| - k)$. -/
def absFilterPoly (𝕜 : Type*) [CommRing 𝕜] {α : Type*} (K : Finset ℕ) : Finset α → 𝕜 :=
  fun S ↦ ∏ k ∈ K, ((#S : 𝕜) - (k : 𝕜))

/-- Definitional unfolding of `absFilterPoly`. -/
theorem absFilterPoly_def (𝕜 : Type*) [CommRing 𝕜] {α : Type*} (K : Finset ℕ) :
    absFilterPoly 𝕜 (α := α) K = fun S : Finset α ↦ ∏ k ∈ K, ((#S : 𝕜) - (k : 𝕜)) := by rfl

@[simp, grind =]
theorem absFilterPoly_apply (𝕜 : Type*) [CommRing 𝕜] {α : Type*} (K : Finset ℕ) (S : Finset α) :
    absFilterPoly 𝕜 K S = ∏ k ∈ K, ((#S : 𝕜) - (k : 𝕜)) := by rfl

/-- Whenever every $F \in \mathcal{F}$ satisfies $|F| \in K$, `absFilterPoly ℝ K` vanishes on
$\mathcal{F}$. -/
theorem absFilterPoly_eq_zero_of_mem {α : Type*} {K : Finset ℕ} {𝓕 : Finset (Finset α)}
    (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K) {A : Finset α} (hA : A ∈ 𝓕) :
    absFilterPoly ℝ K A = 0 :=
  (absFilterPoly_apply ℝ K A).trans (prod_eq_zero (h𝓕K A hA) (by simp))

/-- Whenever every $k \in K$ satisfies $|L| - |K| < k$, `absFilterPoly ℝ K I ≠ 0` for
$|I| \le |L| - |K|$. -/
theorem absFilterPoly_ne_zero_of_card_le {α : Type*} {K L : Finset ℕ}
    (hK : ∀ k ∈ K, #L - #K < k) {I : Finset α} (hI : #I ≤ #L - #K) :
    absFilterPoly ℝ K I ≠ 0 := by
  rw [absFilterPoly_apply]
  exact prod_ne_zero_iff.mpr fun k hk ↦
    sub_ne_zero.mpr (Nat.cast_lt.mpr (lt_of_le_of_lt hI (hK k hk))).ne

end ABSPolynomials

section ABSClaims

variable {α : Type*} [DecidableEq α]

private lemma affineInter_mem_multilinearSubmodule {𝕜 : Type*} [Field 𝕜] [Fintype α]
    (A : Finset α) (c : 𝕜) :
    (fun S : Finset α ↦ (#(A ∩ S) : 𝕜) - c) ∈ multilinearSubmodule 𝕜 α 1 := by
  have h1 : (fun S : Finset α ↦ (#(A ∩ S) : 𝕜) - c) =
      (∑ a ∈ A, subsetMonomial 𝕜 {a}) - c • subsetMonomial 𝕜 (∅ : Finset α) := by ext S; simp
  rw [h1]
  exact sub_mem (sum_mem fun a _ ↦ subsetMonomial_mem_multilinearSubmodule (by simp))
    (Submodule.smul_mem _ c (subsetMonomial_mem_multilinearSubmodule (by simp)))

/-- Every ABS intersection polynomial `absInterPoly 𝕜 L A` has multilinear degree at most `#L`. -/
theorem absInterPoly_mem_multilinearSubmodule {𝕜 : Type*} [Field 𝕜] [Fintype α]
    (L : Finset ℕ) (A : Finset α) :
    absInterPoly 𝕜 L A ∈ multilinearSubmodule 𝕜 α #L := by
  have hprod : absInterPoly 𝕜 L A =
      ∏ l ∈ L.filter (· < #A), (fun S : Finset α ↦ (#(A ∩ S) : 𝕜) - (l : 𝕜)) := by
    ext S; simp [Finset.prod_apply]
  exact hprod ▸ prod_mem_multilinearSubmodule (card_filter_le L _)
    fun l _ ↦ affineInter_mem_multilinearSubmodule A (l : 𝕜)

private lemma absFilterPoly_mem_multilinearSubmodule {𝕜 : Type*} [Field 𝕜] [Fintype α]
    (K : Finset ℕ) :
    absFilterPoly 𝕜 K ∈ multilinearSubmodule 𝕜 α #K := by
  have hprod : absFilterPoly 𝕜 K =
      ∏ k ∈ K, (fun S : Finset α ↦ (#(univ ∩ S) : 𝕜) - (k : 𝕜)) := by
    ext S; simp [Finset.prod_apply]
  exact hprod ▸ prod_mem_multilinearSubmodule le_rfl
    fun k _ ↦ affineInter_mem_multilinearSubmodule univ (k : 𝕜)

/-- Whenever `#K ≤ s` and `#I ≤ s - #K`, `subsetMonomial 𝕜 I * absFilterPoly 𝕜 K` belongs to
`multilinearSubmodule 𝕜 α s`. -/
theorem subsetMonomial_mul_absFilterPoly_mem_multilinearSubmodule {𝕜 : Type*} [Field 𝕜]
    [Fintype α] {K : Finset ℕ} {I : Finset α} {s : ℕ} (hrs : #K ≤ s) (hI : #I ≤ s - #K) :
    subsetMonomial 𝕜 I * absFilterPoly 𝕜 K ∈ multilinearSubmodule 𝕜 α s :=
  multilinearSubmodule_mono (by omega : #I + #K ≤ s)
    (mul_mem_multilinearSubmodule (subsetMonomial_mem_multilinearSubmodule le_rfl)
      (absFilterPoly_mem_multilinearSubmodule K))

/-- Over $\mathbb{R}$, `absInterPoly ℝ L A A` is nonzero since $|A| - \ell > 0$ for $\ell < |A|$. -/
theorem absInterPoly_self_ne_zero (L : Finset ℕ) (A : Finset α) :
    absInterPoly ℝ L A A ≠ 0 := by
  rw [absInterPoly_apply, inter_self]
  exact prod_ne_zero_iff.mpr fun l hl ↦
    sub_ne_zero.mpr (Nat.cast_lt.mpr (mem_filter.mp hl).2).ne'

/-- On a cardinality-nondecreasing injective enumeration $A_1, \dots, A_m$ of an $L$-intersecting
family $\mathcal{F}$, `absInterPoly 𝕜 L (A i) (A j) = 0` for all $j < i$. -/
theorem absInterPoly_eq_zero_of_lt {𝕜 : Type*} [CommRing 𝕜] {m : ℕ} {L : Finset ℕ}
    {𝓕 : Finset (Finset α)} {A : Fin m → Finset α}
    (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α)))
    (hA_inj : Function.Injective A) (hA_mem : ∀ i, A i ∈ 𝓕)
    (hA_mono : ∀ j i, j < i → #(A j) ≤ #(A i)) {j i : Fin m} (hji : j < i) :
    absInterPoly 𝕜 L (A i) (A j) = 0 := by
  have hne : A i ≠ A j := fun h ↦ hji.ne' (hA_inj h)
  have hnot_sub : ¬ A i ⊆ A j := fun hsub ↦
    hne (eq_of_subset_of_card_le hsub (hA_mono j i hji))
  have hssub : A i ∩ A j ⊂ A i :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnot_sub (inter_eq_left.mp h)⟩
  have hl_mem : #(A i ∩ A j) ∈ L.filter (· < #(A i)) :=
    mem_filter.mpr ⟨mem_coe.mp (h𝓕L (hA_mem i) (hA_mem j) hne), card_lt_card hssub⟩
  exact (absInterPoly_apply 𝕜 L (A i) (A j)).trans (prod_eq_zero hl_mem (by simp))

/-- Triangular evaluation of the real ABS intersection polynomials: $f_i(A_i) \neq 0$ and
$f_i(A_j) = 0$ for $j < i$. -/
theorem absInterPoly_triangular {m : ℕ} {L : Finset ℕ} {𝓕 : Finset (Finset α)}
    {A : Fin m → Finset α} (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α)))
    (hA_inj : Function.Injective A) (hA_mem : ∀ i, A i ∈ 𝓕)
    (hA_mono : ∀ j i, j < i → #(A j) ≤ #(A i)) :
    (∀ i : Fin m, absInterPoly ℝ L (A i) (A i) ≠ 0) ∧
      (∀ j i : Fin m, j < i → absInterPoly ℝ L (A i) (A j) = 0) :=
  ⟨fun i ↦ absInterPoly_self_ne_zero L (A i),
    fun _ _ hji ↦ absInterPoly_eq_zero_of_lt h𝓕L hA_inj hA_mem hA_mono hji⟩

private lemma eq_zero_of_triangular_eval {𝕜 β : Type*} [Field 𝕜] {m : ℕ} {A : Fin m → β}
    {f : Fin m → β → 𝕜} {c : Fin m → 𝕜} (hdiag : ∀ i, f i (A i) ≠ 0)
    (htri : ∀ j i, j < i → f i (A j) = 0) (hc : ∀ j, ∑ i : Fin m, c i * f i (A j) = 0) :
    ∀ i, c i = 0 := by
  classical
  by_contra! hnot
  let supp : Finset (Fin m) := univ.filter fun i ↦ c i ≠ 0
  have hsupp_ne : supp.Nonempty := let ⟨i, hi⟩ := hnot; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let i₀ : Fin m := supp.min' hsupp_ne
  have heval := hc i₀
  rw [sum_eq_single i₀] at heval
  · exact (mem_filter.mp (min'_mem supp hsupp_ne)).2
      ((mul_eq_zero.mp heval).resolve_right (hdiag i₀))
  · intro i _ hne
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · have hci : c i = 0 := by
        by_contra hci
        exact not_lt_of_ge (min'_le supp i (mem_filter.mpr ⟨mem_univ i, hci⟩)) hlt
      rw [hci, zero_mul]
    · exact absurd rfl hne
    · rw [htri i₀ i hgt, mul_zero]
  · exact fun hmem ↦ absurd (mem_univ i₀) hmem

/-- On a cardinality-nondecreasing injective enumeration $A_1, \dots, A_m$ of an $L$-intersecting
family $\mathcal{F}$, $(\mathrm{absInterPoly}\ \mathbb{R}\ L\ A_i)_{i < m}$ is linearly
independent. -/
theorem linearIndependent_absInterPoly_of_mono {m : ℕ} {L : Finset ℕ} {𝓕 : Finset (Finset α)}
    {A : Fin m → Finset α} (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α)))
    (hA_inj : Function.Injective A) (hA_mem : ∀ i, A i ∈ 𝓕)
    (hA_mono : ∀ j i, j < i → #(A j) ≤ #(A i)) :
    LinearIndependent ℝ (fun i : Fin m ↦ absInterPoly ℝ L (A i)) := by
  obtain ⟨hdiag, htri⟩ := absInterPoly_triangular h𝓕L hA_inj hA_mem hA_mono
  rw [Fintype.linearIndependent_iff]
  exact fun _ hc ↦ eq_zero_of_triangular_eval hdiag htri fun j ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc (A j)

/-- For any $L$-intersecting family $\mathcal{F}$, $(\mathrm{absInterPoly}\ \mathbb{R}\ L\ A)_{A
\in \mathcal{F}}$ is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_absInterPoly {L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) :
    LinearIndependent ℝ (fun A : ↥𝓕 ↦ absInterPoly ℝ L A.1) := by
  obtain ⟨e, he_mono⟩ := exists_card_mono_equiv 𝓕
  have hli := linearIndependent_absInterPoly_of_mono h𝓕L
    (Subtype.val_injective.comp e.injective) (fun i ↦ (e i).2) he_mono
  simpa [Function.comp_def] using hli.comp e.symm e.symm.injective

/-- Whenever every $k \in K$ satisfies $|L| - |K| < k$, $\{x_I g_K : |I| \le |L| - |K|\}$ is
linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_subsetMonomial_mul_absFilterPoly [Fintype α] {K L : Finset ℕ}
    (hK : ∀ k ∈ K, #L - #K < k) :
    LinearIndependent ℝ
      (fun I : ↥({I : Finset α | #I ≤ #L - #K} : Finset (Finset α)) ↦
        subsetMonomial ℝ I.1 * absFilterPoly ℝ K) :=
  linearIndependent_subsetMonomial_mul_real fun _ hI ↦ absFilterPoly_ne_zero_of_card_le hK hI

/-- Field-polymorphic three-block linear independence of $\{f_i\} \cup \{x_I g : |I| \le t\} \cup
\{x_J : J \in \mathcal{J}\}$ under upper-triangularity of $(f_i)$ on $(A_i) \subseteq \mathcal{F}$,
vanishing of $g$ and $x_J$ on $\mathcal{F}$, nonvanishing of $g$ for $|I| \le t$, and $|J| > t$. -/
theorem linearIndependent_threeBlock_adjoin {𝕜 : Type*} [Field 𝕜] [Fintype α] {m t : ℕ}
    {𝓕 𝓙 : Finset (Finset α)} {A : Fin m → Finset α} {f : Fin m → Finset α → 𝕜}
    {g : Finset α → 𝕜} (hA_mem : ∀ i, A i ∈ 𝓕) (hf_diag : ∀ i, f i (A i) ≠ 0)
    (hf_tri : ∀ j i, j < i → f i (A j) = 0) (hg_zero : ∀ F ∈ 𝓕, g F = 0)
    (hg_ne : ∀ I : Finset α, #I ≤ t → g I ≠ 0) (h𝓙_gt : ∀ J ∈ 𝓙, t < #J)
    (h𝓙_zero : ∀ J ∈ 𝓙, ∀ F ∈ 𝓕, subsetMonomial 𝕜 J F = 0) :
    LinearIndependent 𝕜
      (Sum.elim f
        (Sum.elim
          (fun I : ↥({I : Finset α | #I ≤ t} : Finset (Finset α)) ↦ subsetMonomial 𝕜 I.1 * g)
          (fun J : ↥𝓙 ↦ subsetMonomial 𝕜 J.1))) := by
  let ℐ : Finset (Finset α) := {I : Finset α | #I ≤ t}
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_left : ∀ i : Fin m, c (Sum.inl i) = 0 := by
    refine eq_zero_of_triangular_eval hf_diag hf_tri fun j ↦ ?_
    have heval : (∑ i : Fin m, c (Sum.inl i) * f i (A j)) +
        ((∑ I : ↥ℐ, c (Sum.inr (Sum.inl I)) * (subsetMonomial 𝕜 I.1 (A j) * g (A j))) +
          (∑ J : ↥𝓙, c (Sum.inr (Sum.inr J)) * subsetMonomial 𝕜 J.1 (A j))) = 0 := by
      simpa [ℐ, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Fintype.sum_sum_type] using
        congr_fun hc (A j)
    have hmid : ∑ I : ↥ℐ, c (Sum.inr (Sum.inl I)) * (subsetMonomial 𝕜 I.1 (A j) * g (A j)) = 0 :=
      sum_eq_zero fun I _ ↦ by rw [hg_zero (A j) (hA_mem j), mul_zero, mul_zero]
    have hright : ∑ J : ↥𝓙, c (Sum.inr (Sum.inr J)) * subsetMonomial 𝕜 J.1 (A j) = 0 :=
      sum_eq_zero fun J _ ↦ by rw [h𝓙_zero J.1 J.2 (A j) (hA_mem j), mul_zero]
    rwa [hmid, hright, add_zero, add_zero] at heval
  have hrem : ∑ x : ↥ℐ ⊕ ↥𝓙, c (Sum.inr x) •
      Sum.elim (fun I : ↥ℐ ↦ subsetMonomial 𝕜 I.1 * g) (fun J : ↥𝓙 ↦ subsetMonomial 𝕜 J.1) x =
        0 := by
    have hsum : (∑ i : Fin m, c (Sum.inl i) • f i) + ∑ x : ↥ℐ ⊕ ↥𝓙, c (Sum.inr x) •
        Sum.elim (fun I : ↥ℐ ↦ subsetMonomial 𝕜 I.1 * g) (fun J : ↥𝓙 ↦ subsetMonomial 𝕜 J.1) x =
          0 := by simpa [ℐ, Fintype.sum_sum_type] using hc
    have hleft_vec : ∑ i : Fin m, c (Sum.inl i) • f i = 0 :=
      sum_eq_zero fun i _ ↦ by rw [hc_left i, zero_smul]
    rwa [hleft_vec, zero_add] at hsum
  have hadj := Fintype.linearIndependent_iff.mp
    (linearIndependent_subsetMonomial_mul_adjoin hg_ne h𝓙_gt) (fun x ↦ c (Sum.inr x)) hrem
  rintro (i | x)
  · exact hc_left i
  · exact hadj x

/-- Linear independence over $\mathbb{R}$ of $\{f_i : i < m\} \cup \{x_I g_K : |I| \le |L| - |K|\}
\cup \{x_J : J \in \bigcup_{j = |L| - |K| + 1}^{|L|} \mathcal{N}_j(\mathcal{F})\}$. -/
theorem linearIndependent_absThreeBlock_real [Fintype α] {m : ℕ} {K L : Finset ℕ}
    {𝓕 : Finset (Finset α)} {A : Fin m → Finset α} (hK : ∀ k ∈ K, #L - #K < k)
    (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K) (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α)))
    (hA_inj : Function.Injective A) (hA_mem : ∀ i, A i ∈ 𝓕)
    (hA_mono : ∀ j i, j < i → #(A j) ≤ #(A i)) :
    LinearIndependent ℝ
      (Sum.elim (fun i : Fin m ↦ absInterPoly ℝ L (A i))
        (Sum.elim
          (fun I : ↥({I : Finset α | #I ≤ #L - #K} : Finset (Finset α)) ↦
            subsetMonomial ℝ I.1 * absFilterPoly ℝ K)
          (fun J : ↥((Icc (#L - #K + 1) #L).biUnion fun j ↦ nonShadow j 𝓕) ↦
            subsetMonomial ℝ J.1))) := by
  obtain ⟨hdiag, htri⟩ := absInterPoly_triangular h𝓕L hA_inj hA_mem hA_mono
  refine linearIndependent_threeBlock_adjoin hA_mem hdiag htri
    (fun F hF ↦ absFilterPoly_eq_zero_of_mem h𝓕K hF)
    (fun _ hI ↦ absFilterPoly_ne_zero_of_card_le hK hI) ?_ ?_
  · intro J hJ
    rcases mem_biUnion.mp hJ with ⟨j, hj, hJn⟩
    rw [(mem_nonShadow_iff.mp hJn).1]; have := (mem_Icc.mp hj).1; omega
  · intro J hJ F hF
    rcases mem_biUnion.mp hJ with ⟨j, _, hJn⟩
    exact subsetMonomial_eq_zero_of_mem_nonShadow hJn hF

end ABSClaims

/-! ### 3. Multilevel Non-Shadow ABS Theorem and Classical ABS Bound -/

section MainTheorem

variable {α : Type*} [DecidableEq α] [Fintype α]

private lemma card_add_sum_nonShadow_le_absBound_of_threeBlock {𝕜 : Type*} [Field 𝕜]
    {K L : Finset ℕ} {𝓕 : Finset (Finset α)} (hrs : #K ≤ #L)
    {f : Fin #𝓕 → Finset α → 𝕜} (hf_mem : ∀ i, f i ∈ multilinearSubmodule 𝕜 α #L)
    (hli : LinearIndependent 𝕜
      (Sum.elim f
        (Sum.elim
          (fun I : ↥({I : Finset α | #I ≤ #L - #K} : Finset (Finset α)) ↦
            subsetMonomial 𝕜 I.1 * absFilterPoly 𝕜 K)
          (fun J : ↥((Icc (#L - #K + 1) #L).biUnion fun j ↦ nonShadow j 𝓕) ↦
            subsetMonomial 𝕜 J.1)))) :
    #𝓕 + ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) ≤ absBound (Fintype.card α) #L #K := by
  let ℐ : Finset (Finset α) := {I : Finset α | #I ≤ #L - #K}
  let 𝓙 : Finset (Finset α) := (Icc (#L - #K + 1) #L).biUnion fun j ↦ nonShadow j 𝓕
  let B := Sum.elim f (Sum.elim (fun I : ↥ℐ ↦ subsetMonomial 𝕜 I.1 * absFilterPoly 𝕜 K)
    (fun J : ↥𝓙 ↦ subsetMonomial 𝕜 J.1))
  have hB_mem : ∀ x : Fin #𝓕 ⊕ (↥ℐ ⊕ ↥𝓙), B x ∈ multilinearSubmodule 𝕜 α #L := by
    rintro (i | (I | J))
    · exact hf_mem i
    · exact subsetMonomial_mul_absFilterPoly_mem_multilinearSubmodule hrs (mem_filter.mp I.2).2
    · rcases mem_biUnion.mp J.2 with ⟨j, hj, hJn⟩
      exact subsetMonomial_mem_multilinearSubmodule
        ((mem_nonShadow_iff.mp hJn).1.trans_le (mem_Icc.mp hj).2)
  let B' : Fin #𝓕 ⊕ (↥ℐ ⊕ ↥𝓙) → multilinearSubmodule 𝕜 α #L := fun x ↦ ⟨B x, hB_mem x⟩
  have hB'_li : LinearIndependent 𝕜 B' := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    exact fun c hc x ↦ hli c (by simpa [B', B] using congr_arg Subtype.val hc) x
  have hdim := hB'_li.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    finrank_multilinearSubmodule] at hdim
  have hcardℐ : #ℐ = ∑ i ∈ range (#L - #K + 1), (Fintype.card α).choose i :=
    card_filter_card_le_eq_sum_choose (#L - #K)
  have hcard𝓙 : #𝓙 = ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) :=
    card_biUnion fun _ _ _ _ hij ↦ disjoint_nonShadow_of_ne hij 𝓕
  have hsplit := sum_range_add_absBound (Fintype.card α) hrs
  omega

private lemma sum_card_nonShadow_add_sum_card_levelShadow (s r : ℕ) (𝓕 : Finset (Finset α)) :
    (∑ j ∈ Icc (s - r + 1) s, #(nonShadow j 𝓕)) +
        (∑ j ∈ Icc (s - r + 1) s, #(levelShadow j 𝓕)) =
      absBound (Fintype.card α) s r := by
  rw [← sum_add_distrib, absBound_def]
  exact sum_congr rfl fun j _ ↦ card_nonShadow_add_card_levelShadow j 𝓕

/-- Equivalence between the multilevel non-shadow bound and the level-shadow bound. -/
theorem card_add_sum_nonShadow_le_absBound_iff (s r : ℕ) (𝓕 : Finset (Finset α)) :
    #𝓕 + ∑ j ∈ Icc (s - r + 1) s, #(nonShadow j 𝓕) ≤ absBound (Fintype.card α) s r ↔
      #𝓕 ≤ ∑ j ∈ Icc (s - r + 1) s, #(levelShadow j 𝓕) := by
  have hpart := sum_card_nonShadow_add_sum_card_levelShadow s r 𝓕
  omega

/-- **Multilevel Non-Shadow Alon–Babai–Suzuki Theorem** (non-shadow form): if $|K| \le |L|$,
$k > |L| - |K|$ for all $k \in K$, and $\mathcal{F}$ is an $L$-intersecting family with member
sizes in $K$, then $|\mathcal{F}| + \sum_{j = |L| - |K| + 1}^{|L|} |\mathcal{N}_j(\mathcal{F})| \le
N(|\alpha|, |L|, |K|)$. -/
theorem card_add_sum_nonShadow_le_absBound {K L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (hrs : #K ≤ #L) (hK : ∀ k ∈ K, #L - #K < k) (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K)
    (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) :
    #𝓕 + ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) ≤ absBound (Fintype.card α) #L #K := by
  obtain ⟨e, he_mono⟩ := exists_card_mono_equiv 𝓕
  exact card_add_sum_nonShadow_le_absBound_of_threeBlock hrs
    (fun i ↦ absInterPoly_mem_multilinearSubmodule L (e i).1)
    (linearIndependent_absThreeBlock_real hK h𝓕K h𝓕L
      (Subtype.val_injective.comp e.injective) (fun i ↦ (e i).2) he_mono)

/-- **Multilevel Non-Shadow Alon–Babai–Suzuki Theorem** (shadow form): under the same hypotheses,
$|\mathcal{F}| \le \sum_{j = |L| - |K| + 1}^{|L|} |\partial_j \mathcal{F}|$. -/
theorem card_le_sum_levelShadow {K L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (hrs : #K ≤ #L) (hK : ∀ k ∈ K, #L - #K < k) (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K)
    (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ j ∈ Icc (#L - #K + 1) #L, #(levelShadow j 𝓕) :=
  (card_add_sum_nonShadow_le_absBound_iff #L #K 𝓕).mp
    (card_add_sum_nonShadow_le_absBound hrs hK h𝓕K h𝓕L)

/-- **Alon–Babai–Suzuki Nonuniform Restricted-Intersection Theorem**: under the same hypotheses,
$|\mathcal{F}| \le N(|\alpha|, |L|, |K|)$. -/
theorem card_le_absBound {K L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (hrs : #K ≤ #L) (hK : ∀ k ∈ K, #L - #K < k) (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K)
    (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) :
    #𝓕 ≤ absBound (Fintype.card α) #L #K :=
  Nat.le_of_add_right_le (card_add_sum_nonShadow_le_absBound hrs hK h𝓕K h𝓕L)

end MainTheorem

/-! ### 4. Sharpness, Near-Extremal Stability, and Extremal Shadow Coverage -/

section SharpnessAndExtremality

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Sharpness of the multilevel non-shadow ABS bound: for $r \le s \le |\alpha|$,
$L = \{0, \dots, s - 1\}$, $K = \{s - r + 1, \dots, s\}$, and
$\mathcal{F} = \bigcup_{k \in K} \binom{\alpha}{k}$ satisfy all hypotheses with nonempty full
top-level shadows $\partial_j \mathcal{F} = \binom{\alpha}{j}$ and $|\mathcal{F}| =
N(|\alpha|, |L|, |K|) = \sum_{j = |L| - |K| + 1}^{|L|} |\partial_j \mathcal{F}|$. -/
theorem sharpness_multilevel_nonShadow {r s : ℕ} (hrs : r ≤ s) (hsn : s ≤ Fintype.card α) :
    let L : Finset ℕ := range s;
    let K : Finset ℕ := Icc (s - r + 1) s;
    let 𝓕 : Finset (Finset α) := K.biUnion fun k ↦ (univ : Finset α).powersetCard k;
    #K = r ∧ #L = s ∧ #K ≤ #L ∧ (∀ k ∈ K, #L - #K < k) ∧ (∀ F ∈ 𝓕, #F ∈ K) ∧
      Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α)) ∧
      (∀ j ∈ Icc (s - r + 1) s,
        levelShadow j 𝓕 = (univ : Finset α).powersetCard j ∧ (levelShadow j 𝓕).Nonempty) ∧
      #𝓕 = absBound (Fintype.card α) #L #K ∧
      #𝓕 = ∑ j ∈ Icc (#L - #K + 1) #L, #(levelShadow j 𝓕) := by
  dsimp only
  have hcardK : #(Icc (s - r + 1) s) = r := by rw [Nat.card_Icc]; omega
  have hcardL : #(range s) = s := card_range s
  have hK_gt : ∀ k ∈ Icc (s - r + 1) s, #(range s) - #(Icc (s - r + 1) s) < k := fun k hk ↦ by
    have := (mem_Icc.mp hk).1; omega
  let K : Finset ℕ := Icc (s - r + 1) s
  let 𝓕 : Finset (Finset α) := K.biUnion fun k ↦ (univ : Finset α).powersetCard k
  have h𝓕K : ∀ F ∈ 𝓕, #F ∈ K := subset_biUnion_powersetCard_univ_iff.mp Subset.rfl
  have h𝓕L : Set.IsIntersectingOf (range s : Set ℕ) (𝓕 : Set (Finset α)) :=
    (isIntersectingOf_filter_card_le s).anti fun A hA ↦
      mem_coe.mpr (mem_filter.mpr ⟨mem_univ A, (mem_Icc.mp (h𝓕K A hA)).2⟩)
  have hshadow : ∀ j ∈ K,
      levelShadow j 𝓕 = (univ : Finset α).powersetCard j ∧ (levelShadow j 𝓕).Nonempty := by
    intro j hj
    have heq : levelShadow j 𝓕 = (univ : Finset α).powersetCard j :=
      Subset.antisymm (levelShadow_subset_powersetCard j 𝓕) fun T hT ↦
        mem_levelShadow_iff.mpr ⟨mem_powersetCard_univ.mp hT, T, mem_biUnion.mpr ⟨j, hj, hT⟩,
          Subset.rfl⟩
    refine ⟨heq, ?_⟩
    rw [heq, ← card_pos, card_powersetCard, card_univ]
    exact Nat.choose_pos ((mem_Icc.mp hj).2.trans hsn)
  have hcard𝓕 : #𝓕 = absBound (Fintype.card α) s r := by
    rw [card_biUnion (fun _ _ _ _ hij ↦ disjoint_powersetCard_of_ne hij univ univ), absBound_def]
    exact sum_congr rfl fun k _ ↦ by rw [card_powersetCard, card_univ]
  refine ⟨hcardK, hcardL, by omega, hK_gt, h𝓕K, h𝓕L, hshadow, by rwa [hcardL, hcardK], ?_⟩
  rw [hcardL, hcardK, hcard𝓕, absBound_def]
  exact sum_congr rfl fun j hj ↦ by rw [(hshadow j hj).1, card_powersetCard, card_univ]

/-- Non-degenerate concrete witness on `Fin 5` (`n = 5`, `s = 3`, `r = 2`):
$\binom{[5]}{2} \cup \binom{[5]}{3}$ is $\{0, 1, 2\}$-intersecting of cardinality
$20 = N(5, 3, 2) > \binom{5}{3} = 10$ and covers both top shadow levels $j = 2, 3$. -/
theorem sharpness_multilevel_nonShadow_fin5 :
    let L : Finset ℕ := range 3;
    let K : Finset ℕ := Icc 2 3;
    let 𝓕 : Finset (Finset (Fin 5)) := K.biUnion fun k ↦ (univ : Finset (Fin 5)).powersetCard k;
    Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset (Fin 5))) ∧
      #𝓕 = 20 ∧ absBound 5 #L #K = 20 ∧ (5 : ℕ).choose 3 < #𝓕 ∧
      levelShadow 2 𝓕 = (univ : Finset (Fin 5)).powersetCard 2 ∧
      levelShadow 3 𝓕 = (univ : Finset (Fin 5)).powersetCard 3 := by
  have h := sharpness_multilevel_nonShadow (α := Fin 5) (r := 2) (s := 3) (by decide) (by decide)
  rcases h with ⟨hK, hL, _, _, _, h𝓕L, hsh, hcard, _⟩
  have habs : absBound 5 3 2 = 20 := by rw [absBound_def]; decide
  have hcard20 :
      #((Icc 2 3 : Finset ℕ).biUnion fun k ↦ (univ : Finset (Fin 5)).powersetCard k) = 20 := by
    simpa [Fintype.card_fin, hL, hK, habs] using hcard
  have hchoose : (5 : ℕ).choose 3 = 10 := by decide
  exact ⟨h𝓕L, hcard20, by simpa [hL, hK] using habs, by omega,
    (hsh 2 (by decide)).1, (hsh 3 (by decide)).1⟩

/-- Near-extremal stability: if $N(|\alpha|, |L|, |K|) \le |\mathcal{F}| + \Delta$, then
$\sum_{j = |L| - |K| + 1}^{|L|} |\mathcal{N}_j(\mathcal{F})| \le \Delta$. -/
theorem sum_nonShadow_le_of_le_add {K L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (hrs : #K ≤ #L) (hK : ∀ k ∈ K, #L - #K < k) (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K)
    (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) {Δ : ℕ}
    (hΔ : absBound (Fintype.card α) #L #K ≤ #𝓕 + Δ) :
    ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) ≤ Δ := by
  have hmain := card_add_sum_nonShadow_le_absBound hrs hK h𝓕K h𝓕L
  omega

/-- Extremal vanishing of top-level non-shadows: if $|\mathcal{F}| = N(|\alpha|, |L|, |K|)$, then
$\mathcal{N}_j(\mathcal{F}) = \emptyset$ for every $j \in \{|L| - |K| + 1, \dots, |L|\}$. -/
theorem nonShadow_eq_empty_of_card_eq_absBound {K L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (hrs : #K ≤ #L) (hK : ∀ k ∈ K, #L - #K < k) (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K)
    (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α)))
    (heq : #𝓕 = absBound (Fintype.card α) #L #K) :
    ∀ j ∈ Icc (#L - #K + 1) #L, nonShadow j 𝓕 = ∅ := by
  have h0 : ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) ≤ 0 :=
    sum_nonShadow_le_of_le_add hrs hK h𝓕K h𝓕L (by omega)
  intro j hj
  exact card_eq_zero.mp ((sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)) j hj)

end SharpnessAndExtremality

/-! ### 5. Modular Multilevel Non-Shadow ABS Theorem over $\mathbb{F}_p$ -/

section ModularNonShadow

private lemma natCast_mem_image_zmod_iff {p m : ℕ} {S : Finset ℕ} :
    (m : ZMod p) ∈ (S.image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) ↔
      ∃ s ∈ S, ∃ q : ℤ, (m : ℤ) = (s : ℤ) + (p : ℤ) * q := by
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, hcast⟩
    have hint : ((s : ℤ) : ZMod p) = ((m : ℤ) : ZMod p) := by simpa using hcast
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub (s : ℤ) (m : ℤ) p).mp hint with ⟨q, hq⟩
    exact ⟨s, hs, q, by omega⟩
  · rintro ⟨s, hs, q, hq⟩
    have hdvd : (p : ℤ) ∣ (m : ℤ) - (s : ℤ) := ⟨q, by omega⟩
    exact ⟨s, hs, by simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (s : ℤ) (m : ℤ) p).mpr hdvd⟩

/-- Characterization of modular set-size membership `(#F : ZMod p) ∈ K.image Nat.cast` as
$|F| \in K + p\mathbb{Z}$. -/
theorem card_mem_image_zmod_iff {α : Type*} {p : ℕ} {K : Finset ℕ} {F : Finset α} :
    (#F : ZMod p) ∈ (K.image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) ↔
      ∃ k ∈ K, ∃ q : ℤ, (#F : ℤ) = (k : ℤ) + (p : ℤ) * q :=
  natCast_mem_image_zmod_iff

/-- Characterization of `Set.IsModIntersectingOf` against `L.image Nat.cast` as pairwise
intersection membership $|E \cap F| \in L + p\mathbb{Z}$ for distinct $E, F \in \mathcal{F}$. -/
theorem isModIntersectingOf_image_natCast_iff {α : Type*} [DecidableEq α] {p : ℕ}
    {L : Finset ℕ} {𝓕 : Finset (Finset α)} :
    Set.IsModIntersectingOf p
        ((L.image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
        (𝓕 : Set (Finset α)) ↔
      ∀ E ∈ 𝓕, ∀ F ∈ 𝓕, E ≠ F → ∃ l ∈ L, ∃ q : ℤ, (#(E ∩ F) : ℤ) = (l : ℤ) + (p : ℤ) * q := by
  rw [Set.isModIntersectingOf_iff]
  exact ⟨fun h E hE F hF hne ↦ natCast_mem_image_zmod_iff.mp (mem_coe.mp (h hE hF hne)),
    fun h E hE F hF hne ↦ mem_coe.mpr (natCast_mem_image_zmod_iff.mpr (h E hE F hF hne))⟩

section PrimeField

variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℕ} [Fact p.Prime]

/-- **Modular Multilevel Non-Shadow Alon–Babai–Suzuki Theorem** (non-shadow form): for prime $p$
and disjoint sets $K, L \subseteq \{0, \dots, p - 1\}$ with $|K| \le |L|$ and $k > |L| - |K|$ for
every $k \in K$, every modular $L$-intersecting family $\mathcal{F}$ of subsets of $\alpha$ with
member sizes in $K + p\mathbb{Z}$ satisfies
$|\mathcal{F}| + \sum_{j = |L| - |K| + 1}^{|L|} |\mathcal{N}_j(\mathcal{F})| \le
N(|\alpha|, |L|, |K|)$. -/
theorem card_add_sum_nonShadow_le_absBound_mod {K L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (hKp : ∀ k ∈ K, k < p) (hLp : ∀ l ∈ L, l < p) (hKL : Disjoint K L) (hrs : #K ≤ #L)
    (hK : ∀ k ∈ K, #L - #K < k)
    (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ (K.image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)))
    (h𝓕L : Set.IsModIntersectingOf p
      ((L.image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 + ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) ≤ absBound (Fintype.card α) #L #K := by
  obtain ⟨e, he_mono⟩ := exists_card_mono_equiv 𝓕
  refine card_add_sum_nonShadow_le_absBound_of_threeBlock (𝕜 := ZMod p) hrs
    (fun i ↦ absInterPoly_mem_multilinearSubmodule L (e i).1) ?_
  refine linearIndependent_threeBlock_adjoin (fun i ↦ (e i).2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    rcases mem_image.mp (h𝓕K (e i).1 (e i).2) with ⟨k, hkK, hk_eq⟩
    rw [absInterPoly_apply, inter_self]
    refine prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr fun heq ↦ ?_
    have hlL : l ∈ L := (mem_filter.mp hl).1
    have hval := congr_arg ZMod.val (hk_eq.trans heq)
    rw [ZMod.val_natCast_of_lt (hKp k hkK), ZMod.val_natCast_of_lt (hLp l hlL)] at hval
    exact disjoint_left.mp hKL hkK (hval ▸ hlL)
  · intro j i hji
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hji.ne' (e.injective (Subtype.ext h))
    have hnot_sub : ¬ (e i).1 ⊆ (e j).1 := fun hsub ↦
      hne (eq_of_subset_of_card_le hsub (he_mono j i hji))
    have hssub : (e i).1 ∩ (e j).1 ⊂ (e i).1 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnot_sub (inter_eq_left.mp h)⟩
    rcases mem_image.mp (mem_coe.mp (h𝓕L (e i).2 (e j).2 hne)) with ⟨l, hlL, hl_eq⟩
    have hl_le : l ≤ #((e i).1 ∩ (e j).1) := by
      have hval := congr_arg ZMod.val hl_eq
      rw [ZMod.val_natCast_of_lt (hLp l hlL), ZMod.val_natCast] at hval
      exact hval ▸ Nat.mod_le #((e i).1 ∩ (e j).1) p
    have hl_filt : l ∈ L.filter (· < #(e i).1) :=
      mem_filter.mpr ⟨hlL, lt_of_le_of_lt hl_le (card_lt_card hssub)⟩
    exact (absInterPoly_apply (ZMod p) L (e i).1 (e j).1).trans
      (prod_eq_zero hl_filt (by rw [← hl_eq, sub_self]))
  · intro F hF
    rcases mem_image.mp (h𝓕K F hF) with ⟨k, hkK, hk_eq⟩
    exact (absFilterPoly_apply (ZMod p) K F).trans (prod_eq_zero hkK (by rw [← hk_eq, sub_self]))
  · intro I hI
    rw [absFilterPoly_apply]
    refine prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr fun heq ↦ ?_
    have hIk_lt : #I < k := lt_of_le_of_lt hI (hK k hk)
    have hval := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_trans hIk_lt (hKp k hk)),
      ZMod.val_natCast_of_lt (hKp k hk)] at hval
    exact hIk_lt.ne hval
  · intro J hJ
    rcases mem_biUnion.mp hJ with ⟨j, hj, hJn⟩
    rw [(mem_nonShadow_iff.mp hJn).1]; have := (mem_Icc.mp hj).1; omega
  · intro J hJ F hF
    rcases mem_biUnion.mp hJ with ⟨j, _, hJn⟩
    exact subsetMonomial_eq_zero_of_mem_nonShadow hJn hF

/-- **Modular Multilevel Non-Shadow Alon–Babai–Suzuki Theorem** (shadow form): under the same
modular hypotheses, $|\mathcal{F}| \le \sum_{j = |L| - |K| + 1}^{|L|} |\partial_j \mathcal{F}|$. -/
theorem card_le_sum_levelShadow_mod {K L : Finset ℕ} {𝓕 : Finset (Finset α)}
    (hKp : ∀ k ∈ K, k < p) (hLp : ∀ l ∈ L, l < p) (hKL : Disjoint K L) (hrs : #K ≤ #L)
    (hK : ∀ k ∈ K, #L - #K < k)
    (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ (K.image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)))
    (h𝓕L : Set.IsModIntersectingOf p
      ((L.image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ j ∈ Icc (#L - #K + 1) #L, #(levelShadow j 𝓕) :=
  (card_add_sum_nonShadow_le_absBound_iff #L #K 𝓕).mp
    (card_add_sum_nonShadow_le_absBound_mod hKp hLp hKL hrs hK h𝓕K h𝓕L)

end PrimeField

end ModularNonShadow

end Papers.arxiv_2603_10309
