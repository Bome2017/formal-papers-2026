module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "Weakly Q-ideals of
   commutative rings", arXiv:2606.08055, https://arxiv.org/abs/2606.08055v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Localization.Defs
public import Papers.arxiv_2606_08055.Defs

import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Weakly $Q$-Ideals under Localization, Direct Products, and Nagata Idealization

This module formalizes the ring-theoretic constructions on weakly $Q$-ideals from Mahdi Anbarloei,
*Weakly $Q$-ideals of commutative rings* (`arXiv:2606.08055`):

1. **Localization**: transfer of the weakly $Q$-ideal property to $S^{-1} A$ when
   $Q \cap S = \varnothing$, and descent back to $A$ when $S$ is disjoint from $Z(A)$,
   $Z_I(A)$, and $Z_Q(A)$.
2. **Direct products**: the repaired equivalence characterizing when $I_1 \times I_2$ is a weakly
   $(Q_1 \times Q_2)$-ideal of $A_1 \times A_2$ for nontrivial commutative rings $A_1, A_2$,
   together with its simplification when $Q_1 \times Q_2 \neq A_1 \times A_2$, two concrete
   erratum counterexamples on $\mathbb{Z} \times \mathbb{Z}$, and a `[Nontrivial]` sharpness
   witness on $\mathbb{Q}[X, Y]/(X^2, XY, Y^2) \times \{0\}$.
3. **Nagata idealization**: the Anderson–Winders criterion characterizing when $I(+)N$ is an ideal
   of $A(+)M$ by $I M \subseteq N$, descent of the weakly $Q$-ideal property from $I(+)N$ to $I$,
   the exact equivalence for $I(+)M$ to be a weakly $(Q(+)M)$-ideal of $A(+)M$, and concrete
   idealization witnesses.

## Main declarations

- `Papers.arxiv_2606_08055.isWeaklyQIdeal_map_localization`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_of_map_localization`,
  `Papers.arxiv_2606_08055.exists_isWeaklyQIdeal_localization_int`:
  forward and backward localization transfers for weakly $Q$-ideals and a concrete witness at
  $\mathbb{Z}[1/3]$.
- `Papers.arxiv_2606_08055.tfae_isWeaklyQIdeal_prod`,
  `Papers.arxiv_2606_08055.tfae_isWeaklyQIdeal_prod_of_prod_ne_top`:
  repaired characterizations of weakly $(Q_1 \times Q_2)$-ideals in direct products
  $A_1 \times A_2$.
- `Papers.arxiv_2606_08055.RatDual2`,
  `Papers.arxiv_2606_08055.erratum_prod_qideal_without_top_int`,
  `Papers.arxiv_2606_08055.erratum_prod_top_ambient_int`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_prod_not_isQIdeal_subsingleton_factor`:
  the model ring $\mathbb{Q}[X, Y]/(X^2, XY, Y^2)$, two $\mathbb{Z} \times \mathbb{Z}$
  counterexamples for the direct-product errata, and the Lean `[Nontrivial]` binder sharpness
  witness.
- `Papers.arxiv_2606_08055.isIdeal_prodSet_iff_smul_le`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_of_prodIdeal`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_prodIdeal_top_iff`:
  the Anderson–Winders ideal criterion and the descent and characterization theorems for Nagata
  idealizations `TrivSqZeroExt A M`.
- `Papers.arxiv_2606_08055.RatDual2Residue`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_prodIdeal_int`,
  `Papers.arxiv_2606_08055.not_isWeaklyQIdeal_prodIdeal_ratDual2`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_prodIdeal_ratDual2_residue`:
  concrete idealization witnesses exhibiting both the positive annihilator criterion and its
  failure when zero products are not annihilated by $M$.

## Source correspondence

From `wQideals.tex`:

- Section 2, Theorem `\label{7}`(1) (lines 221–224, 229): `isWeaklyQIdeal_map_localization`.
- Section 2, Theorem `\label{7}`(2) (lines 221–227, 231): `isWeaklyQIdeal_of_map_localization`
  (generalized by omitting the hypothesis $Q \cap S = \varnothing$, needed only in part (1)).
- Section 2, Theorem `\label{8}` (lines 233–247): repaired in `tfae_isWeaklyQIdeal_prod` and
  `tfae_isWeaklyQIdeal_prod_of_prod_ne_top` (making the standard nontrivial-ring assumptions
  `[Nontrivial A₁]` and `[Nontrivial A₂]` explicit, witnessed by
  `isWeaklyQIdeal_prod_not_isQIdeal_subsingleton_factor`), with erratum counterexamples
  `erratum_prod_qideal_without_top_int` and `erratum_prod_top_ambient_int`.
- Section 2, idealization criterion (line 248): `isIdeal_prodSet_iff_smul_le`.
- Section 2, Theorem `\label{9}` (lines 251–256): `isWeaklyQIdeal_of_prodIdeal` (generalized by
  omitting the unused hypotheses $I \neq A$ and $Q \neq A$, as $I \neq A$ follows from
  $I(+)N \neq A(+)M$).
- Section 2, Theorem `\label{10}` (lines 261–272): `isWeaklyQIdeal_prodIdeal_top_iff` (generalized
  by omitting the unused properness assumptions $I \neq A$ and $Q \neq A$ and the unused submodule
  parameter $N$).

## Formalization Notes

In `wQideals.tex` (`arXiv:2606.08055`), Theorem `\label{8}` (lines 233–247) asserts that for a
nonzero proper ideal $I_1 \times I_2$ of $A_1 \times A_2$, (1) $I_1 \times I_2$ is a weakly
$(Q_1 \times Q_2)$-ideal, (2) $I_1$ is a $Q_1$-ideal with $I_2 = A_2$ or $I_2$ is a $Q_2$-ideal
with $I_1 = A_1$, and (3) $I_1 \times I_2$ is a $(Q_1 \times Q_2)$-ideal are equivalent. Two
conditions are missing from the statement:

1. **(2) requires $Q_2 = A_2$ (resp. $Q_1 = A_1$)**: when $I_2 = A_2$ and $Q_2 \neq A_2$,
   condition (2) can hold while $I_1 \times I_2 \nsubseteq Q_1 \times Q_2$, violating both (1) and
   (3) (see `erratum_prod_qideal_without_top_int` on $\mathbb{Z} \times \mathbb{Z}$).
2. **Ambient top ideal $Q_1 = A_1, Q_2 = A_2$**: when $Q_1 = A_1$ and $Q_2 = A_2$,
   $I_1 \times I_2$ is a $(Q_1 \times Q_2)$-ideal (and hence weakly $(Q_1 \times Q_2)$-ideal) for
   every nonzero proper ideal $I_1 \times I_2$, even when $I_1 \neq A_1$ and $I_2 \neq A_2$ (see
   `erratum_prod_top_ambient_int` on $\mathbb{Z} \times \mathbb{Z}$).
-/

@[expose] public section

namespace Papers.arxiv_2606_08055

private theorem isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime := by
  refine ⟨?_, fun {x y} hxy ↦ ?_⟩
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide
  · simp only [Ideal.mem_span_singleton, Int.dvd_iff_emod_eq_zero] at hxy ⊢
    rw [Int.mul_emod] at hxy
    rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
      rcases Int.emod_two_eq_zero_or_one y with hy | hy <;> simp_all

private theorem isWeaklyQIdeal_span_four_span_two_int :
    IsWeaklyQIdeal (Ideal.span {(2 : ℤ)}) (Ideal.span {(4 : ℤ)}) := by
  refine ⟨?_, fun {x y} _ hxy hxQ ↦ ?_⟩
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide
  · have h2 : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
    have h2xy : x * y ∈ Ideal.span {(2 : ℤ)} := by
      have hle : Ideal.span {(4 : ℤ)} ≤ Ideal.span {(2 : ℤ)} :=
        Ideal.span_singleton_le_span_singleton.mpr (by decide)
      exact hle hxy
    have h2y : y ∈ Ideal.span {(2 : ℤ)} := (h2.mem_or_mem h2xy).resolve_left hxQ
    have hxQ0 : x ∉ Ideal.span {(2 : ℤ)} := hxQ
    simp only [Ideal.mem_span_singleton] at hxy hxQ h2y ⊢
    obtain ⟨k, hk⟩ := hxy
    obtain ⟨m, rfl⟩ := h2y
    have h2mul : 2 * (x * m) = 2 * (2 * k) := by
      calc
        2 * (x * m) = x * (2 * m) := by ring
        _ = 4 * k := hk
        _ = 2 * (2 * k) := by ring
    have h2xm : 2 * k = x * m := (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2mul).symm
    have hxmr : x * m ∈ Ideal.span {(2 : ℤ)} :=
      Ideal.mem_span_singleton.mpr ⟨k, h2xm.symm⟩
    have hm : m ∈ Ideal.span {(2 : ℤ)} := (h2.mem_or_mem hxmr).resolve_left hxQ0
    obtain ⟨n, rfl⟩ := Ideal.mem_span_singleton.mp hm
    exact ⟨n, by ring⟩

/-! ### Localization of weakly $Q$-ideals -/

section Localization

variable {A Rₛ : Type*} [CommRing A] [CommRing Rₛ] [Algebra A Rₛ]
variable (S : Submonoid A) [IsLocalization S Rₛ]

/-- If $I$ is a weakly $Q$-ideal of $A$ and $Q \cap S = \varnothing$, then $S^{-1} I$ is a
weakly $S^{-1} Q$-ideal of $S^{-1} A$. -/
theorem isWeaklyQIdeal_map_localization {Q I : Ideal A} (hQS : Disjoint (Q : Set A) S)
    (hI : IsWeaklyQIdeal Q I) :
    IsWeaklyQIdeal (Q.map (algebraMap A Rₛ)) (I.map (algebraMap A Rₛ)) := by
  refine ⟨(IsLocalization.map_algebraMap_ne_top_iff_disjoint S Rₛ I).mpr
    (hQS.symm.mono_right hI.le), ?_⟩
  intro z₁ z₂ hne hmem hz₁
  obtain ⟨x, s₁, rfl⟩ := IsLocalization.exists_mk'_eq S z₁
  obtain ⟨y, s₂, rfl⟩ := IsLocalization.exists_mk'_eq S z₂
  rw [← IsLocalization.mk'_mul] at hne hmem
  obtain ⟨t, ht, htxy⟩ :=
    (IsLocalization.mk'_mem_map_algebraMap_iff S Rₛ I (x * y) (s₁ * s₂)).mp hmem
  have hxty_mem : x * (t * y) ∈ I := by
    rwa [mul_left_comm] at htxy
  have hxty_ne : x * (t * y) ≠ 0 := by
    intro h0
    apply hne
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨t, ht⟩, ?_⟩
    simpa [mul_left_comm] using h0
  have hxQ : x ∉ Q := by
    intro hx
    apply hz₁
    exact (IsLocalization.mk'_mem_iff (M := S) (S := Rₛ)).mpr (Ideal.mem_map_of_mem _ hx)
  have hty : t * y ∈ I := hI.mem_of_mul_mem hxty_ne hxty_mem hxQ
  exact (IsLocalization.mk'_mem_map_algebraMap_iff S Rₛ I y s₂).mpr ⟨t, ht, hty⟩

/-- If $S^{-1} I$ is a weakly $S^{-1} Q$-ideal of $S^{-1} A$ and $S$ is disjoint from $Z(A)$,
$Z_I(A)$, and $Z_Q(A)$, then $I$ is a weakly $Q$-ideal of $A$. The condition
$Q \cap S = \varnothing$ is not required for this direction. -/
theorem isWeaklyQIdeal_of_map_localization {Q I : Ideal A}
    (hSZ : Disjoint (S : Set A) (Ring.zeroDivisors A))
    (hSZI : Disjoint (S : Set A) (idealZeroDivisors I))
    (hSZQ : Disjoint (S : Set A) (idealZeroDivisors Q))
    (hmap : IsWeaklyQIdeal (Q.map (algebraMap A Rₛ)) (I.map (algebraMap A Rₛ))) :
    IsWeaklyQIdeal Q I := by
  refine ⟨fun hI ↦ hmap.ne_top (by rw [hI, Ideal.map_top]), ?_⟩
  intro x y hne hmem hxQ
  have hmap_ne : algebraMap A Rₛ x * algebraMap A Rₛ y ≠ 0 := by
    intro h0
    rw [← map_mul, IsLocalization.map_eq_zero_iff S Rₛ] at h0
    obtain ⟨t, ht⟩ := h0
    exact Set.disjoint_left.mp hSZ t.2 ⟨x * y, hne, ht⟩
  have hmap_mem : algebraMap A Rₛ x * algebraMap A Rₛ y ∈ I.map (algebraMap A Rₛ) := by
    rw [← map_mul]
    exact Ideal.mem_map_of_mem (algebraMap A Rₛ) hmem
  have hmap_x : algebraMap A Rₛ x ∉ Q.map (algebraMap A Rₛ) := by
    intro hxq
    obtain ⟨r, hrS, hrx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff S Rₛ Q x).mp hxq
    exact Set.disjoint_left.mp hSZQ hrS ⟨x, hxQ, hrx⟩
  have hmap_y : algebraMap A Rₛ y ∈ I.map (algebraMap A Rₛ) :=
    hmap.mem_of_mul_mem hmap_ne hmap_mem hmap_x
  obtain ⟨u, huS, huy⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S Rₛ I y).mp hmap_y
  by_contra hyI
  exact Set.disjoint_left.mp hSZI huS ⟨y, hyI, huy⟩

end Localization

section LocalizationWitness

/-- In the localization $\mathbb{Z}[1/3]$, the ideal $\langle 4 \rangle \mathbb{Z}[1/3]$ is a
weakly $\langle 2 \rangle \mathbb{Z}[1/3]$-ideal, and $\mathbb{Z}[1/3]$ satisfies all disjointness
hypotheses for localization transfer and descent. -/
theorem exists_isWeaklyQIdeal_localization_int :
    let Q : Ideal ℤ := Ideal.span {2}
    let I : Ideal ℤ := Ideal.span {4}
    let S : Submonoid ℤ := Submonoid.powers (3 : ℤ)
    IsWeaklyQIdeal (Q.map (algebraMap ℤ (Localization S)))
      (I.map (algebraMap ℤ (Localization S))) ∧
      Disjoint (S : Set ℤ) (Ring.zeroDivisors ℤ) ∧
      Disjoint (S : Set ℤ) (idealZeroDivisors I) ∧
      Disjoint (S : Set ℤ) (idealZeroDivisors Q) ∧
      IsWeaklyQIdeal Q I := by
  intro Q I S
  have hmod : ∀ n : ℕ, (3 : ℤ) ^ n % 2 = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Int.mul_emod, ih]
      decide
  have hQS : Disjoint (Q : Set ℤ) S := by
    rw [Set.disjoint_left]
    rintro x hxQ ⟨n, rfl⟩
    have hx0 : (3 : ℤ) ^ n % 2 = 0 := Int.emod_eq_zero_of_dvd (Ideal.mem_span_singleton.mp hxQ)
    have h1 := hmod n
    omega
  have hmap := isWeaklyQIdeal_map_localization (Rₛ := Localization S) S hQS
    isWeaklyQIdeal_span_four_span_two_int
  have hSZ : Disjoint (S : Set ℤ) (Ring.zeroDivisors ℤ) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ ⟨s, hs, h0⟩
    exact hs ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero n (by decide)))
  have hSZQ : Disjoint (S : Set ℤ) (idealZeroDivisors Q) := by
    rw [Set.disjoint_left]
    rintro x hxS ⟨s, hsQ, hxs⟩
    have hxQ : x ∈ Q := (isPrime_span_two_int.mem_or_mem hxs).resolve_right hsQ
    exact Set.disjoint_left.mp hQS hxQ hxS
  have hSZI : Disjoint (S : Set ℤ) (idealZeroDivisors I) := by
    rw [Set.disjoint_left]
    rintro x hxS ⟨s, hsI, hxs⟩
    obtain ⟨n, rfl⟩ := hxS
    have hle : I ≤ Q := Ideal.span_singleton_le_span_singleton.mpr (by decide)
    have h2xs : (3 : ℤ) ^ n * s ∈ Q := hle hxs
    have h3n_not : (3 : ℤ) ^ n ∉ Q := fun hq ↦ Set.disjoint_left.mp hQS hq ⟨n, rfl⟩
    have hsQ : s ∈ Q := (isPrime_span_two_int.mem_or_mem h2xs).resolve_left h3n_not
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hxs
    obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.mp hsQ
    have h2mul : 2 * ((3 : ℤ) ^ n * m) = 2 * (2 * k) := by
      calc
        2 * ((3 : ℤ) ^ n * m) = (3 : ℤ) ^ n * (2 * m) := by ring
        _ = 4 * k := hk
        _ = 2 * (2 * k) := by ring
    have h2xm : (3 : ℤ) ^ n * m = 2 * k := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2mul
    have hmQ : m ∈ Q :=
      (isPrime_span_two_int.mem_or_mem (Ideal.mem_span_singleton.mpr ⟨k, h2xm⟩)).resolve_left
        h3n_not
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hmQ
    exact hsI (Ideal.mem_span_singleton.mpr ⟨r, by ring⟩)
  exact ⟨hmap, hSZ, hSZI, hSZQ,
    isWeaklyQIdeal_of_map_localization S hSZ hSZI hSZQ hmap⟩

end LocalizationWitness

/-! ### Direct products and repaired characterization -/

section DirectProduct

/-- Repaired direct-product characterization of weakly $(Q_1 \times Q_2)$-ideals in $A_1 \times A_2$
for nontrivial commutative rings $A_1$ and $A_2$. -/
theorem tfae_isWeaklyQIdeal_prod {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    [Nontrivial A₁] [Nontrivial A₂] {Q₁ I₁ : Ideal A₁} {Q₂ I₂ : Ideal A₂}
    (hne_bot : I₁.prod I₂ ≠ ⊥) (hne_top : I₁.prod I₂ ≠ ⊤) :
    List.TFAE
      [ IsWeaklyQIdeal (Q₁.prod Q₂) (I₁.prod I₂)
      , (IsQIdeal Q₁ I₁ ∧ I₂ = ⊤ ∧ Q₂ = ⊤) ∨
          (IsQIdeal Q₂ I₂ ∧ I₁ = ⊤ ∧ Q₁ = ⊤) ∨
          (Q₁ = ⊤ ∧ Q₂ = ⊤)
      , IsQIdeal (Q₁.prod Q₂) (I₁.prod I₂) ] := by
  tfae_have 1 → 2 := by
    intro h
    by_cases hI₁ : I₁ = ⊤ <;> by_cases hI₂ : I₂ = ⊤
    · exact (hne_top (by simp [hI₁, hI₂])).elim
    · refine Or.inr (Or.inl ⟨⟨hI₂, fun {x y} hxy hx ↦ ?_⟩, hI₁, ?_⟩)
      · have hprod_mem : ((1 : A₁), x) * (1, y) ∈ I₁.prod I₂ := by
          simp [hI₁, hxy]
        have hprod_ne : ((1 : A₁), x) * (1, y) ≠ 0 := by
          intro h0
          have h10 : (1 : A₁) = 0 := by simpa using congrArg Prod.fst h0
          exact one_ne_zero h10
        have hx_not : ((1 : A₁), x) ∉ Q₁.prod Q₂ := by
          simp [hx]
        exact (h.mem_of_mul_mem hprod_ne hprod_mem hx_not).2
      · rw [Ideal.eq_top_iff_one]
        have h10 : ((1 : A₁), (0 : A₂)) ∈ I₁.prod I₂ := by simp [hI₁]
        exact (h.le h10).1
    · refine Or.inl ⟨⟨hI₁, fun {x y} hxy hx ↦ ?_⟩, hI₂, ?_⟩
      · have hprod_mem : (x, (1 : A₂)) * (y, 1) ∈ I₁.prod I₂ := by
          simp [hI₂, hxy]
        have hprod_ne : (x, (1 : A₂)) * (y, 1) ≠ 0 := by
          intro h0
          have h10 : (1 : A₂) = 0 := by simpa using congrArg Prod.snd h0
          exact one_ne_zero h10
        have hx_not : (x, (1 : A₂)) ∉ Q₁.prod Q₂ := by
          simp [hx]
        exact (h.mem_of_mul_mem hprod_ne hprod_mem hx_not).1
      · rw [Ideal.eq_top_iff_one]
        have h01 : ((0 : A₁), (1 : A₂)) ∈ I₁.prod I₂ := by simp [hI₂]
        exact (h.le h01).2
    · obtain ⟨⟨x, y⟩, hxy_mem, hxy_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
      have hQ₁ : Q₁ = ⊤ := by
        by_contra hQ1
        have hmul_mem : ((1 : A₁), y) * (x, 1) ∈ I₁.prod I₂ := by
          simpa using hxy_mem
        have hmul_ne : ((1 : A₁), y) * (x, 1) ≠ 0 := by
          simpa using hxy_ne
        have h1y : ((1 : A₁), y) ∉ Q₁.prod Q₂ := by
          intro hmem
          exact (Ideal.ne_top_iff_one Q₁).mp hQ1 hmem.1
        have hx1 : (x, (1 : A₂)) ∈ I₁.prod I₂ := h.mem_of_mul_mem hmul_ne hmul_mem h1y
        exact hI₂ ((Ideal.eq_top_iff_one I₂).mpr hx1.2)
      have hQ₂ : Q₂ = ⊤ := by
        by_contra hQ2
        have hmul_mem : (x, (1 : A₂)) * (1, y) ∈ I₁.prod I₂ := by
          simpa using hxy_mem
        have hmul_ne : (x, (1 : A₂)) * (1, y) ≠ 0 := by
          simpa using hxy_ne
        have hx1 : (x, (1 : A₂)) ∉ Q₁.prod Q₂ := by
          intro hmem
          exact (Ideal.ne_top_iff_one Q₂).mp hQ2 hmem.2
        have h1y : ((1 : A₁), y) ∈ I₁.prod I₂ := h.mem_of_mul_mem hmul_ne hmul_mem hx1
        exact hI₁ ((Ideal.eq_top_iff_one I₁).mpr h1y.1)
      exact Or.inr (Or.inr ⟨hQ₁, hQ₂⟩)
  tfae_have 2 → 3 := by
    rintro (⟨hQ1, rfl, rfl⟩ | ⟨hQ2, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨fun htop ↦ hQ1.ne_top ((Ideal.prod_eq_top_iff.mp htop).1), ?_⟩
      rintro ⟨x, y⟩ ⟨w, z⟩ hmem hx
      rw [Ideal.mem_prod] at hx ⊢
      have hxQ : x ∉ Q₁ := fun hxq ↦ hx ⟨hxq, Submodule.mem_top⟩
      exact ⟨hQ1.mem_of_mul_mem hmem.1 hxQ, Submodule.mem_top⟩
    · refine ⟨fun htop ↦ hQ2.ne_top ((Ideal.prod_eq_top_iff.mp htop).2), ?_⟩
      rintro ⟨x, y⟩ ⟨w, z⟩ hmem hx
      rw [Ideal.mem_prod] at hx ⊢
      have hyQ : y ∉ Q₂ := fun hyq ↦ hx ⟨Submodule.mem_top, hyq⟩
      exact ⟨Submodule.mem_top, hQ2.mem_of_mul_mem hmem.2 hyQ⟩
    · rw [Ideal.prod_top_top]
      exact isQIdeal_top_left hne_top
  tfae_have 3 → 1 := fun h ↦ h.isWeaklyQIdeal
  tfae_finish

/-- Simplified direct-product characterization of weakly $(Q_1 \times Q_2)$-ideals when
$Q_1 \times Q_2 \neq A_1 \times A_2$. -/
theorem tfae_isWeaklyQIdeal_prod_of_prod_ne_top {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    [Nontrivial A₁] [Nontrivial A₂] {Q₁ I₁ : Ideal A₁} {Q₂ I₂ : Ideal A₂}
    (hne_bot : I₁.prod I₂ ≠ ⊥) (hne_top : I₁.prod I₂ ≠ ⊤) (hQ : Q₁.prod Q₂ ≠ ⊤) :
    List.TFAE
      [ IsWeaklyQIdeal (Q₁.prod Q₂) (I₁.prod I₂)
      , (IsQIdeal Q₁ I₁ ∧ I₂ = ⊤ ∧ Q₂ = ⊤) ∨
          (IsQIdeal Q₂ I₂ ∧ I₁ = ⊤ ∧ Q₁ = ⊤)
      , IsQIdeal (Q₁.prod Q₂) (I₁.prod I₂) ] := by
  have hbase := tfae_isWeaklyQIdeal_prod (Q₁ := Q₁) (I₁ := I₁) (Q₂ := Q₂) (I₂ := I₂)
    hne_bot hne_top
  tfae_have 1 → 2 := by
    intro h
    rcases (hbase.out 1 2).mp h with h1 | h2 | ⟨rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hQ Ideal.prod_top_top).elim
  tfae_have 2 → 3 := by
    rintro (h1 | h2)
    · exact (hbase.out 2 3).mp (Or.inl h1)
    · exact (hbase.out 2 3).mp (Or.inr (Or.inl h2))
  tfae_have 3 → 1 := fun h ↦ h.isWeaklyQIdeal
  tfae_finish

/-! ### Counterexamples for the direct-product errata -/

/-- Counterexample showing that $I_1$ being a $Q_1$-ideal with $I_2 = A_2$ does not imply
$I_1 \times I_2$ is a weakly $(Q_1 \times Q_2)$-ideal unless $Q_2 = A_2$. -/
theorem erratum_prod_qideal_without_top_int :
    let Q₁ : Ideal ℤ := Ideal.span {2}
    let I₁ : Ideal ℤ := Ideal.span {2}
    let Q₂ : Ideal ℤ := Ideal.span {2}
    let I₂ : Ideal ℤ := ⊤
    I₁.prod I₂ ≠ ⊥ ∧ I₁.prod I₂ ≠ ⊤ ∧ (IsQIdeal Q₁ I₁ ∧ I₂ = ⊤) ∧
      ¬ IsWeaklyQIdeal (Q₁.prod Q₂) (I₁.prod I₂) ∧
      ¬ IsQIdeal (Q₁.prod Q₂) (I₁.prod I₂) := by
  intro Q₁ I₁ Q₂ I₂
  have h2_prime : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  refine ⟨?_, ?_, ⟨⟨h2_prime.ne_top, fun {x y} hxy hx ↦ ?_⟩, rfl⟩, ?_, ?_⟩
  · intro hbot
    have hmem : ((2 : ℤ), (0 : ℤ)) ∈ I₁.prod I₂ := ⟨Ideal.subset_span rfl, Submodule.mem_top⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (by decide : ((2 : ℤ), (0 : ℤ)) ≠ 0) hmem
  · intro htop
    have h1 : ((1 : ℤ), (1 : ℤ)) ∈ I₁.prod I₂ := htop ▸ Submodule.mem_top
    have h1' : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h1.1
    rw [Ideal.mem_span_singleton] at h1'
    omega
  · exact (h2_prime.mem_or_mem hxy).resolve_left hx
  · intro h
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ I₁.prod I₂ := ⟨I₁.zero_mem, Submodule.mem_top⟩
    have h01q : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := (h.le h01).2
    rw [Ideal.mem_span_singleton] at h01q
    omega
  · intro h
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ I₁.prod I₂ := ⟨I₁.zero_mem, Submodule.mem_top⟩
    have h01q : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := (h.le h01).2
    rw [Ideal.mem_span_singleton] at h01q
    omega

/-- Counterexample showing that when $Q_1 = A_1$ and $Q_2 = A_2$, a nonzero proper product ideal
$I_1 \times I_2$ is a $(Q_1 \times Q_2)$-ideal (and weakly $(Q_1 \times Q_2)$-ideal) even when
neither factor equals the ambient ring. -/
theorem erratum_prod_top_ambient_int :
    let Q₁ : Ideal ℤ := ⊤
    let I₁ : Ideal ℤ := Ideal.span {2}
    let Q₂ : Ideal ℤ := ⊤
    let I₂ : Ideal ℤ := Ideal.span {2}
    I₁.prod I₂ ≠ ⊥ ∧ I₁.prod I₂ ≠ ⊤ ∧
      IsWeaklyQIdeal (Q₁.prod Q₂) (I₁.prod I₂) ∧
      IsQIdeal (Q₁.prod Q₂) (I₁.prod I₂) ∧ I₁ ≠ ⊤ ∧ I₂ ≠ ⊤ := by
  intro Q₁ I₁ Q₂ I₂
  have hI_ne : I₁ ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide
  have htop : I₁.prod I₂ ≠ ⊤ := by
    intro h
    exact hI_ne (Ideal.prod_eq_top_iff.mp h).1
  have hq : IsQIdeal (Q₁.prod Q₂) (I₁.prod I₂) := by
    dsimp only [Q₁, Q₂]
    rw [Ideal.prod_top_top]
    exact isQIdeal_top_left htop
  refine ⟨?_, htop, hq.isWeaklyQIdeal, hq, hI_ne, hI_ne⟩
  intro hbot
  have hmem : ((2 : ℤ), (2 : ℤ)) ∈ I₁.prod I₂ :=
    ⟨Ideal.subset_span rfl, Ideal.subset_span rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact (by decide : ((2 : ℤ), (2 : ℤ)) ≠ 0) hmem

/-- The commutative ring $\mathbb{Q}[X, Y] / (X^2, XY, Y^2)$, represented explicitly with rational
coordinates `(fst, snd1, snd2)` corresponding to `fst + snd1 * X + snd2 * Y`. -/
@[ext]
structure RatDual2 where
  /-- Constant coefficient. -/
  fst : ℚ
  /-- Coefficient of $X$. -/
  snd1 : ℚ
  /-- Coefficient of $Y$. -/
  snd2 : ℚ

/-- Definitional unfolding of `RatDual2` equality. -/
theorem ratDual2_ext_iff {x y : RatDual2} :
    x = y ↔ x.fst = y.fst ∧ x.snd1 = y.snd1 ∧ x.snd2 = y.snd2 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h1, h2, h3⟩ ↦ RatDual2.ext h1 h2 h3⟩

instance : Zero RatDual2 :=
  ⟨⟨0, 0, 0⟩⟩

instance : One RatDual2 :=
  ⟨⟨1, 0, 0⟩⟩

instance : Add RatDual2 :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd1 + y.snd1, x.snd2 + y.snd2⟩⟩

instance : Neg RatDual2 :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd1, -x.snd2⟩⟩

instance : Sub RatDual2 :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd1 - y.snd1, x.snd2 - y.snd2⟩⟩

instance : Mul RatDual2 :=
  ⟨fun x y ↦
    ⟨x.fst * y.fst, x.fst * y.snd1 + y.fst * x.snd1, x.fst * y.snd2 + y.fst * x.snd2⟩⟩

instance : NatCast RatDual2 :=
  ⟨fun n ↦ ⟨n, 0, 0⟩⟩

instance : IntCast RatDual2 :=
  ⟨fun n ↦ ⟨n, 0, 0⟩⟩

/-- Constant coordinate of `0 : RatDual2`. -/
@[simp] theorem ratDual2_zero_fst : (0 : RatDual2).fst = 0 := rfl
/-- Coefficient of $X$ in `0 : RatDual2`. -/
@[simp] theorem ratDual2_zero_snd1 : (0 : RatDual2).snd1 = 0 := rfl
/-- Coefficient of $Y$ in `0 : RatDual2`. -/
@[simp] theorem ratDual2_zero_snd2 : (0 : RatDual2).snd2 = 0 := rfl
/-- Constant coordinate of `1 : RatDual2`. -/
@[simp] theorem ratDual2_one_fst : (1 : RatDual2).fst = 1 := rfl
/-- Coefficient of $X$ in `1 : RatDual2`. -/
@[simp] theorem ratDual2_one_snd1 : (1 : RatDual2).snd1 = 0 := rfl
/-- Coefficient of $Y$ in `1 : RatDual2`. -/
@[simp] theorem ratDual2_one_snd2 : (1 : RatDual2).snd2 = 0 := rfl
/-- Constant coordinate of `x + y` in `RatDual2`. -/
@[simp] theorem ratDual2_add_fst (x y : RatDual2) : (x + y).fst = x.fst + y.fst := rfl
/-- Coefficient of $X$ in `x + y` in `RatDual2`. -/
@[simp] theorem ratDual2_add_snd1 (x y : RatDual2) : (x + y).snd1 = x.snd1 + y.snd1 := rfl
/-- Coefficient of $Y$ in `x + y` in `RatDual2`. -/
@[simp] theorem ratDual2_add_snd2 (x y : RatDual2) : (x + y).snd2 = x.snd2 + y.snd2 := rfl
/-- Constant coordinate of `-x` in `RatDual2`. -/
@[simp] theorem ratDual2_neg_fst (x : RatDual2) : (-x).fst = -x.fst := rfl
/-- Coefficient of $X$ in `-x` in `RatDual2`. -/
@[simp] theorem ratDual2_neg_snd1 (x : RatDual2) : (-x).snd1 = -x.snd1 := rfl
/-- Coefficient of $Y$ in `-x` in `RatDual2`. -/
@[simp] theorem ratDual2_neg_snd2 (x : RatDual2) : (-x).snd2 = -x.snd2 := rfl
/-- Constant coordinate of `x - y` in `RatDual2`. -/
@[simp] theorem ratDual2_sub_fst (x y : RatDual2) : (x - y).fst = x.fst - y.fst := rfl
/-- Coefficient of $X$ in `x - y` in `RatDual2`. -/
@[simp] theorem ratDual2_sub_snd1 (x y : RatDual2) : (x - y).snd1 = x.snd1 - y.snd1 := rfl
/-- Coefficient of $Y$ in `x - y` in `RatDual2`. -/
@[simp] theorem ratDual2_sub_snd2 (x y : RatDual2) : (x - y).snd2 = x.snd2 - y.snd2 := rfl
/-- Constant coordinate of `x * y` in `RatDual2`. -/
@[simp] theorem ratDual2_mul_fst (x y : RatDual2) : (x * y).fst = x.fst * y.fst := rfl
/-- Coefficient of $X$ in `x * y` in `RatDual2`. -/
@[simp] theorem ratDual2_mul_snd1 (x y : RatDual2) :
    (x * y).snd1 = x.fst * y.snd1 + y.fst * x.snd1 := rfl
/-- Coefficient of $Y$ in `x * y` in `RatDual2`. -/
@[simp] theorem ratDual2_mul_snd2 (x y : RatDual2) :
    (x * y).snd2 = x.fst * y.snd2 + y.fst * x.snd2 := rfl
/-- Constant coordinate of `(n : RatDual2)` for `n : ℕ`. -/
@[simp] theorem ratDual2_natCast_fst (n : ℕ) : ((n : RatDual2)).fst = n := rfl
/-- Coefficient of $X$ in `(n : RatDual2)` for `n : ℕ`. -/
@[simp] theorem ratDual2_natCast_snd1 (n : ℕ) : ((n : RatDual2)).snd1 = 0 := rfl
/-- Coefficient of $Y$ in `(n : RatDual2)` for `n : ℕ`. -/
@[simp] theorem ratDual2_natCast_snd2 (n : ℕ) : ((n : RatDual2)).snd2 = 0 := rfl
/-- Constant coordinate of `(n : RatDual2)` for `n : ℤ`. -/
@[simp] theorem ratDual2_intCast_fst (n : ℤ) : ((n : RatDual2)).fst = n := rfl
/-- Coefficient of $X$ in `(n : RatDual2)` for `n : ℤ`. -/
@[simp] theorem ratDual2_intCast_snd1 (n : ℤ) : ((n : RatDual2)).snd1 = 0 := rfl
/-- Coefficient of $Y$ in `(n : RatDual2)` for `n : ℤ`. -/
@[simp] theorem ratDual2_intCast_snd2 (n : ℤ) : ((n : RatDual2)).snd2 = 0 := rfl

instance : CommRing RatDual2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  mul_comm x y := by ext <;> simp <;> ring
  npow := npowRec
  natCast := Nat.cast
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast := Int.cast
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance : Nontrivial RatDual2 :=
  ⟨⟨1, 0, by
    intro h
    have h1 : (1 : RatDual2).fst = (0 : RatDual2).fst := congrArg RatDual2.fst h
    simp at h1⟩⟩

/-- The nilpotent generator $X \in \mathbb{Q}[X, Y]/(X^2, XY, Y^2)$. -/
def ratDual2X : RatDual2 :=
  ⟨0, 1, 0⟩

/-- Definitional unfolding of `ratDual2X`. -/
theorem ratDual2X_def : ratDual2X = ⟨0, 1, 0⟩ :=
  rfl

/-- The nilpotent generator $Y \in \mathbb{Q}[X, Y]/(X^2, XY, Y^2)$. -/
def ratDual2Y : RatDual2 :=
  ⟨0, 0, 1⟩

/-- Definitional unfolding of `ratDual2Y`. -/
theorem ratDual2Y_def : ratDual2Y = ⟨0, 0, 1⟩ :=
  rfl

/-- Membership in the principal ideal $\langle X \rangle \le \mathbb{Q}[X, Y]/(X^2, XY, Y^2)$ is
characterized by the vanishing of the constant and $Y$-coefficients. -/
@[simp]
theorem mem_span_ratDual2X_iff {x : RatDual2} :
    x ∈ Ideal.span {ratDual2X} ↔ x.fst = 0 ∧ x.snd2 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp [ratDual2X]
  · rintro ⟨h1, h3⟩
    refine ⟨⟨x.snd1, 0, 0⟩, ?_⟩
    ext <;> simp [ratDual2X, h1, h3]

/-- Lean `[Nontrivial]` binder sharpness witness for `tfae_isWeaklyQIdeal_prod`: over a product
with the zero ring `PUnit` (`A₂ = {0}`), $I_1 \times \top$ can be nonzero, proper, and a weakly
$(Q_1 \times \top)$-ideal without being a $(Q_1 \times \top)$-ideal. -/
theorem isWeaklyQIdeal_prod_not_isQIdeal_subsingleton_factor :
    let Q₁ : Ideal RatDual2 := Ideal.span {ratDual2X}
    let I₁ : Ideal RatDual2 := Ideal.span {ratDual2X}
    let Q₂ : Ideal PUnit := ⊤
    let I₂ : Ideal PUnit := ⊤
    I₁.prod I₂ ≠ ⊥ ∧ I₁.prod I₂ ≠ ⊤ ∧
      IsWeaklyQIdeal (Q₁.prod Q₂) (I₁.prod I₂) ∧
      ¬ IsQIdeal (Q₁.prod Q₂) (I₁.prod I₂) := by
  intro Q₁ I₁ Q₂ I₂
  have hne_bot : I₁.prod I₂ ≠ ⊥ := by
    intro hbot
    have hmem : (ratDual2X, PUnit.unit) ∈ I₁.prod I₂ :=
      ⟨Ideal.subset_span rfl, Submodule.mem_top⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 : ratDual2X.snd1 = 0 := congrArg (fun p ↦ p.1.snd1) hmem
    norm_num [ratDual2X] at h1
  have hne_top : I₁.prod I₂ ≠ ⊤ := by
    intro htop
    have h1 : ((1 : RatDual2), PUnit.unit) ∈ I₁.prod I₂ := htop ▸ Submodule.mem_top
    have h1' := mem_span_ratDual2X_iff.mp h1.1
    norm_num at h1'
  refine ⟨hne_bot, hne_top, ⟨hne_top, ?_⟩, ?_⟩
  · rintro ⟨x, _⟩ ⟨y, _⟩ hne hmem hx
    have hxy_ne : x * y ≠ 0 := by
      intro h0
      exact hne (Prod.ext h0 rfl)
    obtain ⟨hxy1, hxy3⟩ := mem_span_ratDual2X_iff.mp hmem.1
    have hx_not : ¬ (x.fst = 0 ∧ x.snd2 = 0) :=
      fun h ↦ hx ⟨mem_span_ratDual2X_iff.mpr h, trivial⟩
    have hy_mem : y.fst = 0 ∧ y.snd2 = 0 := by
      by_cases hx1 : x.fst = 0
      · have hx3 : x.snd2 ≠ 0 := fun h3 ↦ hx_not ⟨hx1, h3⟩
        have hmul3 : y.fst * x.snd2 = 0 := by simpa [hx1] using hxy3
        have hy1 : y.fst = 0 := (mul_eq_zero.mp hmul3).resolve_right hx3
        exfalso
        apply hxy_ne
        ext <;> simp [hx1, hy1]
      · have hy1 : y.fst = 0 := (mul_eq_zero.mp hxy1).resolve_left hx1
        have hmul3 : x.fst * y.snd2 = 0 := by simpa [hy1] using hxy3
        have hy3 : y.snd2 = 0 := (mul_eq_zero.mp hmul3).resolve_left hx1
        exact ⟨hy1, hy3⟩
    exact ⟨mem_span_ratDual2X_iff.mpr hy_mem, trivial⟩
  · intro hq
    have hmul : (ratDual2Y, PUnit.unit) * (ratDual2Y, PUnit.unit) ∈ I₁.prod I₂ := by
      refine ⟨mem_span_ratDual2X_iff.mpr ?_, Submodule.mem_top⟩
      simp [ratDual2Y]
    have hy_not : (ratDual2Y, PUnit.unit) ∉ Q₁.prod Q₂ := by
      intro hmem
      have h := (mem_span_ratDual2X_iff.mp hmem.1).2
      norm_num [ratDual2Y] at h
    have hy_mem := (hq.mem_of_mul_mem hmul hy_not).1
    have h := (mem_span_ratDual2X_iff.mp hy_mem).2
    norm_num [ratDual2Y] at h

end DirectProduct

/-! ### Nagata idealization -/

section Idealization

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

/-- Anderson–Winders ideal criterion: for an ideal $I \le A$ and an $A$-submodule $N \le M$, the
product subset $I(+)N \subseteq A(+)M$ is the carrier of an ideal of `TrivSqZeroExt A M` if and
only if $I M \subseteq N$. -/
theorem isIdeal_prodSet_iff_smul_le (I : Ideal A) (N : Submodule A M) :
    (∃ J : Ideal (TrivSqZeroExt A M),
      (J : Set (TrivSqZeroExt A M)) = {x | x.fst ∈ I ∧ x.snd ∈ N}) ↔
      ∀ r ∈ I, ∀ m : M, r • m ∈ N := by
  constructor
  · rintro ⟨J, hJ⟩ r hr m
    have hinl : (TrivSqZeroExt.inl r : TrivSqZeroExt A M) ∈ J := by
      change (TrivSqZeroExt.inl r : TrivSqZeroExt A M) ∈ (J : Set (TrivSqZeroExt A M))
      rw [hJ]
      exact ⟨hr, N.zero_mem⟩
    have hmul : TrivSqZeroExt.inr m * (TrivSqZeroExt.inl r : TrivSqZeroExt A M) ∈ J :=
      J.mul_mem_left (TrivSqZeroExt.inr m) hinl
    have hmem : (TrivSqZeroExt.inr m * (TrivSqZeroExt.inl r : TrivSqZeroExt A M)).snd ∈ N := by
      change (TrivSqZeroExt.inr m * (TrivSqZeroExt.inl r : TrivSqZeroExt A M)) ∈
        (J : Set (TrivSqZeroExt A M)) at hmul
      rw [hJ] at hmul
      exact hmul.2
    simpa [op_smul_eq_smul] using hmem
  · intro h
    exact ⟨PaperLib.TrivSqZeroExt.prodIdeal I N h, PaperLib.TrivSqZeroExt.prodIdeal_def I N h⟩

/-- If $I(+)N$ is a weakly $(Q(+)M)$-ideal of $A(+)M$, then $I$ is a weakly $Q$-ideal of $A$.
The properness hypotheses $I \neq A$ and $Q \neq A$ are omitted as redundant. -/
theorem isWeaklyQIdeal_of_prodIdeal {I Q : Ideal A} {N : Submodule A M}
    (hIN : ∀ r ∈ I, ∀ m : M, r • m ∈ N)
    (h : IsWeaklyQIdeal
      (PaperLib.TrivSqZeroExt.prodIdeal Q (⊤ : Submodule A M) (fun _ _ _ ↦ Submodule.mem_top))
      (PaperLib.TrivSqZeroExt.prodIdeal I N hIN)) :
    IsWeaklyQIdeal Q I := by
  refine ⟨fun hI ↦ h.ne_top ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    exact ⟨by simp [hI], N.zero_mem⟩
  · intro x y hne hmem hx
    have hmul_ne : (TrivSqZeroExt.inl x : TrivSqZeroExt A M) * TrivSqZeroExt.inl y ≠ 0 := by
      intro h0
      exact hne (by simpa using congrArg TrivSqZeroExt.fst h0)
    have hmul_mem :
        (TrivSqZeroExt.inl x : TrivSqZeroExt A M) * TrivSqZeroExt.inl y ∈
          PaperLib.TrivSqZeroExt.prodIdeal I N hIN :=
      ⟨by simpa using hmem, by simp [N.zero_mem]⟩
    have hx_not :
        (TrivSqZeroExt.inl x : TrivSqZeroExt A M) ∉
          PaperLib.TrivSqZeroExt.prodIdeal Q (⊤ : Submodule A M)
            (fun _ _ _ ↦ Submodule.mem_top) := by
      simpa [PaperLib.TrivSqZeroExt.inl_mem_prodIdeal_iff] using hx
    exact (h.mem_of_mul_mem hmul_ne hmul_mem hx_not).1

/-- For ideals $I, Q$ of $A$ and a symmetric $A$-bimodule $M$, $I(+)M$ is a weakly $(Q(+)M)$-ideal
of $A(+)M$ if and only if $I$ is a weakly $Q$-ideal of $A$ and every zero product $a b = 0$ with
$a \notin Q$ and $b \notin I$ satisfies $a, b \in \mathrm{Ann}_A(M)$. -/
theorem isWeaklyQIdeal_prodIdeal_top_iff {I Q : Ideal A} :
    IsWeaklyQIdeal
        (PaperLib.TrivSqZeroExt.prodIdeal Q (⊤ : Submodule A M) (fun _ _ _ ↦ Submodule.mem_top))
        (PaperLib.TrivSqZeroExt.prodIdeal I (⊤ : Submodule A M)
          (fun _ _ _ ↦ Submodule.mem_top)) ↔
      IsWeaklyQIdeal Q I ∧
        ∀ a b : A, a * b = 0 → a ∉ Q → b ∉ I →
          a ∈ Module.annihilator A M ∧ b ∈ Module.annihilator A M := by
  constructor
  · intro h
    refine ⟨isWeaklyQIdeal_of_prodIdeal _ h, fun a b hab ha hb ↦ ⟨?_, ?_⟩⟩
    · rw [Module.mem_annihilator]
      intro m
      by_contra hm
      have hmul_ne :
          (TrivSqZeroExt.inl a : TrivSqZeroExt A M) *
            (TrivSqZeroExt.inl b + TrivSqZeroExt.inr m) ≠ 0 := by
        intro h0
        exact hm (by simpa using congrArg TrivSqZeroExt.snd h0)
      have hmul_mem :
          (TrivSqZeroExt.inl a : TrivSqZeroExt A M) *
            (TrivSqZeroExt.inl b + TrivSqZeroExt.inr m) ∈
              PaperLib.TrivSqZeroExt.prodIdeal I (⊤ : Submodule A M)
                (fun _ _ _ ↦ Submodule.mem_top) := by
        refine ⟨?_, Submodule.mem_top⟩
        simp [hab]
      have ha_not :
          (TrivSqZeroExt.inl a : TrivSqZeroExt A M) ∉
            PaperLib.TrivSqZeroExt.prodIdeal Q (⊤ : Submodule A M)
              (fun _ _ _ ↦ Submodule.mem_top) := by
        simpa [PaperLib.TrivSqZeroExt.inl_mem_prodIdeal_iff] using ha
      have hres := h.mem_of_mul_mem hmul_ne hmul_mem ha_not
      exact hb (by simpa using hres.1)
    · rw [Module.mem_annihilator]
      intro m
      by_contra hm
      have hmul_ne :
          (TrivSqZeroExt.inl a + TrivSqZeroExt.inr m : TrivSqZeroExt A M) *
            TrivSqZeroExt.inl b ≠ 0 := by
        intro h0
        exact hm (by simpa [op_smul_eq_smul] using congrArg TrivSqZeroExt.snd h0)
      have hmul_mem :
          (TrivSqZeroExt.inl a + TrivSqZeroExt.inr m : TrivSqZeroExt A M) *
            TrivSqZeroExt.inl b ∈
              PaperLib.TrivSqZeroExt.prodIdeal I (⊤ : Submodule A M)
                (fun _ _ _ ↦ Submodule.mem_top) := by
        refine ⟨?_, Submodule.mem_top⟩
        simp [hab]
      have ha_not :
          (TrivSqZeroExt.inl a + TrivSqZeroExt.inr m : TrivSqZeroExt A M) ∉
            PaperLib.TrivSqZeroExt.prodIdeal Q (⊤ : Submodule A M)
              (fun _ _ _ ↦ Submodule.mem_top) := by
        intro hmem
        exact ha (by simpa using hmem.1)
      have hres := h.mem_of_mul_mem hmul_ne hmul_mem ha_not
      exact hb (by simpa using hres.1)
  · rintro ⟨hI, hann⟩
    refine ⟨fun htop ↦ hI.ne_top ?_, ?_⟩
    · rw [Ideal.eq_top_iff_one]
      have h1 : (1 : TrivSqZeroExt A M) ∈
          PaperLib.TrivSqZeroExt.prodIdeal I (⊤ : Submodule A M)
            (fun _ _ _ ↦ Submodule.mem_top) :=
        htop ▸ Submodule.mem_top
      simpa using h1.1
    · intro x y hne hmem hx
      have hxQ : x.fst ∉ Q := fun hxq ↦ hx ⟨hxq, Submodule.mem_top⟩
      by_cases hxy0 : x.fst * y.fst = 0
      · by_contra hy
        have hyI : y.fst ∉ I := fun hyi ↦ hy ⟨hyi, Submodule.mem_top⟩
        obtain ⟨hxa, hya⟩ := hann x.fst y.fst hxy0 hxQ hyI
        rw [Module.mem_annihilator] at hxa hya
        apply hne
        ext
        · simpa using hxy0
        · simp [op_smul_eq_smul, hxa y.snd, hya x.snd]
      · exact ⟨hI.mem_of_mul_mem hxy0 hmem.1 hxQ, Submodule.mem_top⟩

end Idealization

section IdealizationWitnesses

/-- The residue field $\mathbb{Q}$ viewed as a symmetric module over `RatDual2` via the
augmentation projection `RatDual2.fst`. -/
@[ext]
structure RatDual2Residue where
  /-- Underlying rational scalar. -/
  val : ℚ

/-- Definitional unfolding of `RatDual2Residue` equality. -/
theorem ratDual2Residue_ext_iff {x y : RatDual2Residue} : x = y ↔ x.val = y.val :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ RatDual2Residue.ext h⟩

instance : Zero RatDual2Residue := ⟨⟨0⟩⟩
instance : Add RatDual2Residue := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg RatDual2Residue := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub RatDual2Residue := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Underlying rational value of `0 : RatDual2Residue`. -/
@[simp] theorem ratDual2Residue_zero_val : (0 : RatDual2Residue).val = 0 := rfl
/-- Underlying rational value of `x + y` in `RatDual2Residue`. -/
@[simp] theorem ratDual2Residue_add_val (x y : RatDual2Residue) :
    (x + y).val = x.val + y.val := rfl
/-- Underlying rational value of `-x` in `RatDual2Residue`. -/
@[simp] theorem ratDual2Residue_neg_val (x : RatDual2Residue) : (-x).val = -x.val := rfl
/-- Underlying rational value of `x - y` in `RatDual2Residue`. -/
@[simp] theorem ratDual2Residue_sub_val (x y : RatDual2Residue) :
    (x - y).val = x.val - y.val := rfl

instance : AddCommGroup RatDual2Residue where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

instance : SMul RatDual2 RatDual2Residue := ⟨fun r m ↦ ⟨r.fst * m.val⟩⟩
instance : SMul RatDual2ᵐᵒᵖ RatDual2Residue := ⟨fun r m ↦ ⟨r.unop.fst * m.val⟩⟩

/-- Underlying rational value of `r • m` for `r : RatDual2` and `m : RatDual2Residue`. -/
@[simp] theorem ratDual2Residue_smul_val (r : RatDual2) (m : RatDual2Residue) :
    (r • m).val = r.fst * m.val := rfl

/-- Underlying rational value of `r • m` for `r : RatDual2ᵐᵒᵖ` and `m : RatDual2Residue`. -/
theorem ratDual2Residue_op_smul_val (r : RatDual2ᵐᵒᵖ) (m : RatDual2Residue) :
    (r • m).val = r.unop.fst * m.val := rfl

instance : Module RatDual2 RatDual2Residue where
  one_smul m := by ext; simp
  mul_smul r s m := by ext; simp [mul_assoc]
  smul_zero r := by ext; simp
  smul_add r m n := by ext; simp [mul_add]
  add_smul r s m := by ext; simp [add_mul]
  zero_smul m := by ext; simp

instance : Module RatDual2ᵐᵒᵖ RatDual2Residue where
  one_smul m := by ext; simp [ratDual2Residue_op_smul_val]
  mul_smul r s m := by ext; simp [ratDual2Residue_op_smul_val, mul_assoc]; ring
  smul_zero r := by ext; simp [ratDual2Residue_op_smul_val]
  smul_add r m n := by ext; simp [ratDual2Residue_op_smul_val, mul_add]
  add_smul r s m := by ext; simp [ratDual2Residue_op_smul_val, add_mul]
  zero_smul m := by ext; simp [ratDual2Residue_op_smul_val]

instance : IsCentralScalar RatDual2 RatDual2Residue where
  op_smul_eq_smul _ _ := rfl

/-- Over $\mathbb{Z}(+)\mathbb{Z}$, $\langle 4 \rangle(+) \mathbb{Z}$ is a weakly
$(\langle 2 \rangle(+) \mathbb{Z})$-ideal. -/
theorem isWeaklyQIdeal_prodIdeal_int :
    IsWeaklyQIdeal
      (PaperLib.TrivSqZeroExt.prodIdeal (Ideal.span {(2 : ℤ)}) (⊤ : Submodule ℤ ℤ)
        (fun _ _ _ ↦ Submodule.mem_top))
      (PaperLib.TrivSqZeroExt.prodIdeal (Ideal.span {(4 : ℤ)}) (⊤ : Submodule ℤ ℤ)
        (fun _ _ _ ↦ Submodule.mem_top)) := by
  rw [isWeaklyQIdeal_prodIdeal_top_iff]
  refine ⟨isWeaklyQIdeal_span_four_span_two_int, fun a b hab ha hb ↦ ?_⟩
  rcases mul_eq_zero.mp hab with rfl | rfl
  · exact (ha (Ideal.zero_mem _)).elim
  · exact (hb (Ideal.zero_mem _)).elim

/-- In `RatDual2`, the zero ideal $\bot$ is a weakly $\bot$-ideal, yet $\bot(+) \mathrm{RatDual2}$
is not a weakly $(\bot(+) \mathrm{RatDual2})$-ideal because $X Y = 0$ with $X \notin \mathrm{Ann}$.
-/
theorem not_isWeaklyQIdeal_prodIdeal_ratDual2 :
    IsWeaklyQIdeal (⊥ : Ideal RatDual2) (⊥ : Ideal RatDual2) ∧
      ¬ IsWeaklyQIdeal
        (PaperLib.TrivSqZeroExt.prodIdeal (⊥ : Ideal RatDual2) (⊤ : Submodule RatDual2 RatDual2)
          (fun _ _ _ ↦ Submodule.mem_top))
        (PaperLib.TrivSqZeroExt.prodIdeal (⊥ : Ideal RatDual2) (⊤ : Submodule RatDual2 RatDual2)
          (fun _ _ _ ↦ Submodule.mem_top)) := by
  refine ⟨isWeaklyQIdeal_bot, fun h ↦ ?_⟩
  rw [isWeaklyQIdeal_prodIdeal_top_iff] at h
  have hXY : ratDual2X * ratDual2Y = 0 := by ext <;> simp [ratDual2X, ratDual2Y]
  have hX0 : ratDual2X ∉ (⊥ : Ideal RatDual2) := by
    rw [Ideal.mem_bot]
    intro h0
    have h1 : ratDual2X.snd1 = 0 := congrArg RatDual2.snd1 h0
    norm_num [ratDual2X] at h1
  have hY0 : ratDual2Y ∉ (⊥ : Ideal RatDual2) := by
    rw [Ideal.mem_bot]
    intro h0
    have h1 : ratDual2Y.snd2 = 0 := congrArg RatDual2.snd2 h0
    norm_num [ratDual2Y] at h1
  have hXann := (h.2 ratDual2X ratDual2Y hXY hX0 hY0).1
  rw [Module.mem_annihilator] at hXann
  have h1 : (ratDual2X • (1 : RatDual2)).snd1 = 0 := congrArg RatDual2.snd1 (hXann 1)
  norm_num [ratDual2X, smul_eq_mul] at h1

/-- Over `RatDual2 (+) RatDual2Residue`, $\bot (+) M$ is a weakly $(\bot (+) M)$-ideal even though
$X Y = 0$ with $X, Y \neq 0$, because both $X$ and $Y$ annihilate the residue module $M$. -/
theorem isWeaklyQIdeal_prodIdeal_ratDual2_residue :
    IsWeaklyQIdeal
      (PaperLib.TrivSqZeroExt.prodIdeal (⊥ : Ideal RatDual2)
        (⊤ : Submodule RatDual2 RatDual2Residue) (fun _ _ _ ↦ Submodule.mem_top))
      (PaperLib.TrivSqZeroExt.prodIdeal (⊥ : Ideal RatDual2)
        (⊤ : Submodule RatDual2 RatDual2Residue) (fun _ _ _ ↦ Submodule.mem_top)) := by
  rw [isWeaklyQIdeal_prodIdeal_top_iff]
  refine ⟨isWeaklyQIdeal_bot, fun a b hab ha hb ↦ ?_⟩
  rw [Ideal.mem_bot] at ha hb
  have hab1 : a.fst * b.fst = 0 := congrArg RatDual2.fst hab
  have ha1 : a.fst = 0 := by
    by_contra ha1
    have hb1 : b.fst = 0 := (mul_eq_zero.mp hab1).resolve_left ha1
    have hab2 : a.fst * b.snd1 = 0 := by simpa [hb1] using congrArg RatDual2.snd1 hab
    have hab3 : a.fst * b.snd2 = 0 := by simpa [hb1] using congrArg RatDual2.snd2 hab
    have hb2 : b.snd1 = 0 := (mul_eq_zero.mp hab2).resolve_left ha1
    have hb3 : b.snd2 = 0 := (mul_eq_zero.mp hab3).resolve_left ha1
    exact hb (RatDual2.ext hb1 hb2 hb3)
  have hb1 : b.fst = 0 := by
    by_contra hb1
    have hab2 : b.fst * a.snd1 = 0 := by simpa [ha1] using congrArg RatDual2.snd1 hab
    have hab3 : b.fst * a.snd2 = 0 := by simpa [ha1] using congrArg RatDual2.snd2 hab
    have ha2 : a.snd1 = 0 := (mul_eq_zero.mp hab2).resolve_left hb1
    have ha3 : a.snd2 = 0 := (mul_eq_zero.mp hab3).resolve_left hb1
    exact ha (RatDual2.ext ha1 ha2 ha3)
  refine ⟨Module.mem_annihilator.mpr fun m ↦ ?_, Module.mem_annihilator.mpr fun m ↦ ?_⟩ <;>
    · ext
      simp [ha1, hb1]

end IdealizationWitnesses

end Papers.arxiv_2606_08055
