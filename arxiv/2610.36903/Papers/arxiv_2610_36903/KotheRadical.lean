module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Panasenko, "The Kothe Radical
   in Novikov Algebras", arXiv:2610.36903, https://arxiv.org/abs/2610.36903. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36903.BaerAndSolvable
public import Papers.arxiv_2610_36903.WeaklyRightNilpotent

import Mathlib.Order.Zorn

/-!
# Köthe Radical of Novikov Algebras (`arXiv:2610.36903`, Section 4)

Coincidence of the weakly right nilpotent radical and the Köthe radical, comparison with the Baer
radical, heredity of the Köthe radical, and its structural description as an intersection of prime
$\mathcal{K}$-semisimple ideals from Section 4 of Alexander S. Panasenko's *The Köthe Radical in
Novikov Algebras* (`arXiv:2610.36903`), formalized under standard Lean axioms:

1. **Operator nilpotency from r-nilpotency** (`lem4_1`, `mulRight_pow_eq_zero_of_rpow_eq_zero`,
   `isNilpotent_mulRight_of_rpow_eq_zero`, `linearMulRight_pow_eq_zero_of_rpow_eq_zero`): if
   $x^m = 0$ ($m > 0$), then $R_x^{m+1} = 0$.
2. **Coincidence of $\mathcal{M}$ and $\mathcal{K}$ and comparison with $\mathcal{B}$** (`t4_2`,
   `kotheRadical_eq_weaklyRightNilpotentRadical`, `isRNil_kotheRadical`,
   `isRadicalSemisimple_quotient_kotheRadical`, `kothe_isNovikovRadicalClass`, `c4_3`,
   `baerRadical_le_kotheRadical`, `isRNil_baerRadical`, `c4_4`): a left Novikov ring is weakly
   right nilpotent if and only if it is r-nil, the class of r-nil algebras is radical, and
   $\mathcal{B}(A) \subseteq \mathcal{K}(A) = \mathcal{M}(A)$ with $\mathcal{B}(A)$ r-nil.
3. **Heredity of $\mathcal{K}$** (`subideal_ideal_of_isSemiprime`, `isSemiprime_kotheRadical`,
   `kotheRadical_isHereditaryNovikovRadical`, `kotheRadical_map_subtype_eq_inf`): Panasenko's
   subideal-extension lemma (`[P2022]`, Lemma 6) for semiprime quotients and heredity
   $\mathcal{K}(I) = I \cap \mathcal{K}(A)$.
4. **Structural description and subdirect product** (`lem4_6`, `lem4_7`,
   `kotheRadical_eq_sInf_isPrime_semisimple`, `kotheRadical_eq_sInf_prime_semisimple`,
   `kotheSemisimple_subdirectProduct`): $\mathcal{K}(A)$ is the intersection of all ideals $I$ with
   $A / I$ prime and $\mathcal{K}$-semisimple, and every $\mathcal{K}$-semisimple Novikov algebra
   embeds as a subdirect product of prime $\mathcal{K}$-semisimple Novikov algebras.

## Main declarations

- `Papers.arxiv_2610_36903.lem4_1`,
  `Papers.arxiv_2610_36903.mulRight_pow_eq_zero_of_rpow_eq_zero`,
  `Papers.arxiv_2610_36903.isNilpotent_mulRight_of_rpow_eq_zero`,
  `Papers.arxiv_2610_36903.linearMulRight_pow_eq_zero_of_rpow_eq_zero`
- `Papers.arxiv_2610_36903.t4_2`,
  `Papers.arxiv_2610_36903.kotheRadical_eq_weaklyRightNilpotentRadical`,
  `Papers.arxiv_2610_36903.isRNil_kotheRadical`,
  `Papers.arxiv_2610_36903.isRadicalSemisimple_quotient_kotheRadical`,
  `Papers.arxiv_2610_36903.kothe_isNovikovRadicalClass`,
  `Papers.arxiv_2610_36903.c4_3`,
  `Papers.arxiv_2610_36903.baerRadical_le_kotheRadical`,
  `Papers.arxiv_2610_36903.isRNil_baerRadical`,
  `Papers.arxiv_2610_36903.c4_4`
- `Papers.arxiv_2610_36903.subideal_ideal_of_isSemiprime`,
  `Papers.arxiv_2610_36903.isSemiprime_kotheRadical`,
  `Papers.arxiv_2610_36903.kotheRadical_isHereditaryNovikovRadical`,
  `Papers.arxiv_2610_36903.kotheRadical_map_subtype_eq_inf`
- `Papers.arxiv_2610_36903.lem4_6`, `Papers.arxiv_2610_36903.lem4_7`,
  `Papers.arxiv_2610_36903.kotheRadical_eq_sInf_isPrime_semisimple`,
  `Papers.arxiv_2610_36903.kotheRadical_eq_sInf_prime_semisimple`,
  `Papers.arxiv_2610_36903.kotheSemisimple_subdirectProduct`

## Source correspondence

- `main__10_.tex` (`arXiv:2610.36903`, Section 4, lines 226–317):
  - Lemma 4.1 (`\label{lem4.1}`, lines 232–242) — `lem4_1`,
    `mulRight_pow_eq_zero_of_rpow_eq_zero`, `isNilpotent_mulRight_of_rpow_eq_zero`.
  - Theorem 4.2 (`\label{t4.2}`, lines 246–254) — `t4_2`.
  - Corollary 4.3 (`\label{c4.3}`, lines 256–258) — `kothe_isNovikovRadicalClass`, `c4_3`.
  - Corollary 4.4 (`\label{c4.4}`, lines 262–265) — `baerRadical_le_kotheRadical`,
    `isRNil_baerRadical`, `c4_4`.
  - Theorem (Heredity of $\mathcal{K}$, lines 269–277) and `[P2022]` Lemma 6 —
    `subideal_ideal_of_isSemiprime`, `kotheRadical_isHereditaryNovikovRadical`,
    `kotheRadical_map_subtype_eq_inf`.
  - Lemma 4.6 (`\label{lem4.6}`, lines 281–289) — `lem4_6`.
  - Lemma 4.7 (`\label{lem4.7}`, `[P2026]`, lines 296–300) — `lem4_7`.
  - Theorem (Structural description of $\mathcal{K}(A)$, lines 304–312) —
    `kotheRadical_eq_sInf_isPrime_semisimple`, `kotheRadical_eq_sInf_prime_semisimple`.
  - Corollary (Subdirect product, lines 314–316) — `kotheSemisimple_subdirectProduct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36903

open PaperLib PaperLib.NonAssocIdeal LeftPreLieRing

/-! ### 1. Operator nilpotency from r-nilpotency (Lemma 4.1) -/

section OperatorNilpotency

/-- Shifting identity `(y * x^k) R_x^t = (y * x^{k+1}) R_x^{t-1}` whenever `k + t - 1 ≥ m` and
`x^m = 0`. -/
private lemma leftNormedWord_rpow_shift {A : Type*} [LeftNovikovRing A] {x : A} {m : ℕ}
    (hm : 0 < m) (hxm : rpow x m = 0) (y : A) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hkt : m ≤ k + t - 1) :
    leftNormedWord (y * rpow x k) (List.replicate t x) =
      leftNormedWord (y * rpow x (k + 1)) (List.replicate (t - 1) x) := by
  have ht_eq : t = (t - 1) + 1 := by omega
  rw [ht_eq, List.replicate_succ, leftNormedWord_cons]
  have hmul : (y * rpow x k) * x = associator y (rpow x k) x + y * rpow x (k + 1) := by
    rw [associator_apply, rpow_succ_of_pos x hk]
    abel
  rw [hmul, leftNormedWord_add_left, ← associator_leftNormedWord_mid,
    leftNormedWord_rpow_replicate x hk (t - 1)]
  have hzero : rpow x (k + (t - 1)) = 0 := rpow_eq_zero_of_le hm hxm (by omega)
  rw [hzero, associator_apply]
  simp

/-- Inductive form of Lemma 4.1: `(y * x^k) R_x^t = 0` whenever `1 ≤ k`, `1 ≤ t`, and
`m ≤ k + t - 1`. -/
private lemma leftNormedWord_rpow_eq_zero_of_add_le {A : Type*} [LeftNovikovRing A] {x : A}
    {m : ℕ} (hm : 0 < m) (hxm : rpow x m = 0) (y : A) :
    ∀ t k : ℕ, 1 ≤ k → 1 ≤ t → m ≤ k + t - 1 →
      leftNormedWord (y * rpow x k) (List.replicate t x) = 0 := by
  intro t
  induction t with
  | zero => intro _ _ ht _; omega
  | succ t ih =>
    intro k hk _ hkt
    rcases t with _ | t
    · have hxk : rpow x k = 0 := rpow_eq_zero_of_le hm hxm (by omega)
      simp [hxk]
    · rw [leftNormedWord_rpow_shift hm hxm y hk (by omega) hkt]
      exact ih (k + 1) (by omega) (by omega) (by omega)

/-- **Lemma 4.1**: If `x` is r-nilpotent of index `m > 0` (`rpow x m = 0`) in a left Novikov ring,
then `y R_x^{m+1} = 0` for all `y : A`. -/
theorem lem4_1 {A : Type*} [LeftNovikovRing A] {x : A} {m : ℕ} (hm : 0 < m)
    (hxm : rpow x m = 0) (y : A) : leftNormedWord y (List.replicate (m + 1) x) = 0 := by
  rw [List.replicate_succ, leftNormedWord_cons]
  have h := leftNormedWord_rpow_eq_zero_of_add_le hm hxm y m 1 (le_refl 1) hm (by omega)
  rwa [rpow_one] at h

/-- If `rpow x m = 0` (`m > 0`) in a left Novikov ring `A`, then
`(AddMonoid.End.mulRight x) ^ (m + 1) = 0`. -/
theorem mulRight_pow_eq_zero_of_rpow_eq_zero {A : Type*} [LeftNovikovRing A] {x : A} {m : ℕ}
    (hm : 0 < m) (hxm : rpow x m = 0) : AddMonoid.End.mulRight x ^ (m + 1) = 0 := by
  ext y
  rw [← leftNormedWord_eq_iterate_mulRight, lem4_1 hm hxm y]
  rfl

/-- If `x` is r-nilpotent in a left Novikov ring, then `AddMonoid.End.mulRight x` is nilpotent. -/
theorem isNilpotent_mulRight_of_rpow_eq_zero {A : Type*} [LeftNovikovRing A] {x : A}
    (hx : IsRNilpotent x) : IsNilpotent (AddMonoid.End.mulRight x) := by
  obtain ⟨m, hm, hxm⟩ := (isRNilpotent_iff x).mp hx
  exact ⟨m + 1, mulRight_pow_eq_zero_of_rpow_eq_zero hm hxm⟩

/-- Iterated `R`-linear right multiplication agrees pointwise with `AddMonoid.End.mulRight`. -/
private lemma linearMulRight_pow_apply {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] (x y : A) (k : ℕ) :
    (LinearMap.mulRight R x ^ k) y = (AddMonoid.End.mulRight x ^ k) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (y * x)

/-- If `rpow x m = 0` (`m > 0`) in a left Novikov `R`-algebra `A`, then
`(LinearMap.mulRight R x) ^ (m + 1) = 0`. -/
theorem linearMulRight_pow_eq_zero_of_rpow_eq_zero {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] {x : A} {m : ℕ} (hm : 0 < m) (hxm : rpow x m = 0) :
    LinearMap.mulRight R x ^ (m + 1) = 0 := by
  ext y
  rw [linearMulRight_pow_apply, ← leftNormedWord_eq_iterate_mulRight, lem4_1 hm hxm y]
  rfl

/-- If `x` is r-nilpotent in a left Novikov `R`-algebra, then `LinearMap.mulRight R x` is
nilpotent. -/
theorem isNilpotent_linearMulRight_of_rpow_eq_zero {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] {x : A} (hx : IsRNilpotent x) :
    IsNilpotent (LinearMap.mulRight R x) := by
  obtain ⟨m, hm, hxm⟩ := (isRNilpotent_iff x).mp hx
  exact ⟨m + 1, linearMulRight_pow_eq_zero_of_rpow_eq_zero hm hxm⟩

end OperatorNilpotency

/-! ### 2. Equivalence of weak right nilpotency and r-nilness (Theorem 4.2 & Corollary 4.3) -/

section EquivalenceAndRadicality

/-- Total length of a list whose elements lie in a finite set `F` equals the sum of element
multiplicities over `F`. -/
private lemma list_length_eq_sum_count {α : Type*} [DecidableEq α]
    (F : Finset α) (L : List α) (hL : ∀ y ∈ L, y ∈ F) :
    L.length = ∑ x ∈ F, L.count x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a ∈ F := hL a List.mem_cons_self
    have ih' : L.length = ∑ x ∈ F, L.count x :=
      ih fun y hy ↦ hL y (List.mem_cons_of_mem a hy)
    rw [List.length_cons, ih']
    have hsum : (∑ x ∈ F, (a :: L).count x) =
        (∑ x ∈ F, L.count x) + ∑ x ∈ F, if x = a then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [List.count_cons]
      by_cases hx : x = a
      · simp [hx]
      · simp [hx, Ne.symm hx]
    rw [hsum, Finset.sum_ite_eq']
    simp [ha]

/-- Any list `bs` containing `x` at least `k` times is a permutation of
`List.replicate k x ++ rest`. -/
private lemma perm_replicate_append_of_le_count {α : Type*} [DecidableEq α] {x : α} :
    ∀ (k : ℕ) (bs : List α), k ≤ bs.count x → ∃ rest : List α, bs.Perm (List.replicate k x ++ rest)
  | 0, bs, _ => ⟨bs, by simp⟩
  | k + 1, bs, h => by
    have hx : x ∈ bs := List.count_pos_iff.mp (by omega)
    have hperm : bs.Perm (x :: bs.erase x) := List.perm_cons_erase hx
    have hcount : k ≤ (bs.erase x).count x := by
      have hc := hperm.count_eq x
      rw [List.count_cons_self] at hc
      omega
    obtain ⟨rest, hrest⟩ := perm_replicate_append_of_le_count k (bs.erase x) hcount
    refine ⟨rest, hperm.trans ?_⟩
    rw [List.replicate_succ, List.cons_append]
    exact hrest.cons x

/-- **Theorem 4.2**: A left Novikov ring `A` is weakly right nilpotent if and only if it is
r-nil. -/
theorem t4_2 {A : Type*} [LeftNovikovRing A] : IsWeaklyRightNilpotent A ↔ IsRNil A := by
  classical
  rw [isWeaklyRightNilpotent_iff, isRNil_iff]
  refine ⟨fun h x ↦ ?_, fun h F ↦ ?_⟩
  · obtain ⟨t, ht_spec⟩ := h {x}
    obtain ⟨ht, hnil⟩ := (isRightNilpotentWrt_iff {x} t).mp ht_spec
    refine (isRNilpotent_iff x).mpr ⟨t, ht, hnil (rpow x t) ?_⟩
    rw [Finset.coe_singleton]
    exact IsLeftNormedOfLen.singleton_iff.mpr ⟨ht, rfl⟩
  · by_cases hF : F = ∅
    · subst hF
      refine ⟨1, (isRightNilpotentWrt_iff ∅ 1).mpr ⟨Nat.zero_lt_one, fun w hw ↦ ?_⟩⟩
      rcases (isLeftNormedOfLen_iff _ _ _).mp hw with ⟨a, _, ha, _⟩
      simp at ha
    · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
      choose m hm using fun x : A ↦ (isRNilpotent_iff x).mp (h x)
      let M : ℕ := (∑ x ∈ F, m x) + F.card
      have hM : 0 < M := Nat.add_pos_right _ hFne.card_pos
      refine ⟨M, (isRightNilpotentWrt_iff F M).mpr ⟨hM, fun w hw ↦ ?_⟩⟩
      rcases (isLeftNormedOfLen_iff _ _ _).mp hw with ⟨a, bs, ha, hbs, hlen, rfl⟩
      have hL_len : (a :: bs).length = ∑ x ∈ F, (a :: bs).count x := by
        refine list_length_eq_sum_count F (a :: bs) fun y hy ↦ ?_
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact hbs y hy'
      have hex : ∃ x ∈ F, m x + 1 ≤ (a :: bs).count x := by
        by_contra hcon
        push Not at hcon
        have hsum_le : (∑ x ∈ F, (a :: bs).count x) ≤ ∑ x ∈ F, m x :=
          Finset.sum_le_sum fun x hx ↦ Nat.lt_succ_iff.mp (hcon x hx)
        have hlt : (∑ x ∈ F, m x) + F.card ≤ ∑ x ∈ F, m x := by
          calc
            (∑ x ∈ F, m x) + F.card = M := rfl
            _ = (a :: bs).length := by simp [hlen]
            _ = ∑ x ∈ F, (a :: bs).count x := hL_len
            _ ≤ ∑ x ∈ F, m x := hsum_le
        have hcard : 0 < F.card := hFne.card_pos
        omega
      obtain ⟨x, _, hx_cnt⟩ := hex
      by_cases hax : a = x
      · subst hax
        have hcnt : m a ≤ bs.count a := by
          rw [List.count_cons_self] at hx_cnt
          omega
        obtain ⟨rest, hperm⟩ := perm_replicate_append_of_le_count (m a) bs hcnt
        have hstep : leftNormedWord a (List.replicate (m a) a) = 0 := by
          have h1 := leftNormedWord_rpow_replicate a zero_lt_one (m a)
          rw [rpow_one] at h1
          rw [h1]
          exact rpow_eq_zero_of_le (hm a).1 (hm a).2 (by omega)
        rw [leftNormedWord_perm hperm, leftNormedWord_append, hstep, leftNormedWord_zero]
      · have hcnt : m x + 1 ≤ bs.count x := by
          rw [List.count_cons_of_ne hax] at hx_cnt
          exact hx_cnt
        obtain ⟨rest, hperm⟩ := perm_replicate_append_of_le_count (m x + 1) bs hcnt
        rw [leftNormedWord_perm hperm, leftNormedWord_append,
          lem4_1 (hm x).1 (hm x).2 a, leftNormedWord_zero]

/-- In any left Novikov `R`-algebra, the Köthe radical coincides with the weakly right nilpotent
radical: $\mathcal{K}(A) = \mathcal{M}(A)$. -/
theorem kotheRadical_eq_weaklyRightNilpotentRadical (R A : Type*) [CommRing R]
    [LeftNovikovRing A] [Module R A] :
    kotheRadical R A = weaklyRightNilpotentRadical R A := by
  rw [kotheRadical_def, weaklyRightNilpotentRadical_def]
  congr 1
  ext I
  simp only [Set.mem_ofPred_eq]
  exact (t4_2 (A := ↥I)).symm

/-- The Köthe radical `kotheRadical R A` of a left Novikov `R`-algebra is an r-nil ideal. -/
theorem isRNil_kotheRadical (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] : IsRNil ↥(kotheRadical R A) := by
  rw [kotheRadical_eq_weaklyRightNilpotentRadical R A]
  exact t4_2.mp (isWeaklyRightNilpotent_weaklyRightNilpotentRadical R A)

/-- For every left Novikov `R`-algebra `A`, the quotient `A ⧸ kotheRadical R A` is
$\mathcal{K}$-semisimple. -/
theorem isRadicalSemisimple_quotient_kotheRadical (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] :
    IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ kotheRadical R A) := by
  rw [isRadicalSemisimple_iff, kotheRadical_eq_weaklyRightNilpotentRadical R A]
  intro J hJ
  exact (isRadicalSemisimple_iff R _ _).mp
    (isRadicalSemisimple_quotient_weaklyRightNilpotentRadical R A) J (t4_2.mpr hJ)

/-- A left Novikov `R`-algebra has trivial Köthe radical `kotheRadical R A = ⊥` if and only if
it is $\mathcal{K}$-semisimple. -/
theorem kotheRadical_eq_bot_iff_isRadicalSemisimple (R A : Type*) [CommRing R]
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    kotheRadical R A = ⊥ ↔ IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) A := by
  refine ⟨fun hbot ↦ (isRadicalSemisimple_iff R _ _).mpr fun I hI ↦ ?_,
    fun hsemi ↦ (isRadicalSemisimple_iff R _ _).mp hsemi _ (isRNil_kotheRadical R A)⟩
  exact le_bot_iff.mp ((le_kotheRadical hI).trans hbot.le)

universe u v in
/-- **Corollary 4.3**: In the variety of Novikov `R`-algebras, the class of r-nil algebras is a
radical class. -/
theorem kothe_isNovikovRadicalClass (R : Type v) [CommRing R] :
    IsNovikovRadicalClass R
      (fun (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] ↦ IsRNil A) := by
  rw [isNovikovRadicalClass_def]
  refine ⟨fun f hf hA ↦ hA.map_of_surjective hf, fun A _ _ ↦ ?_⟩
  exact ⟨kotheRadical R A, isRNil_kotheRadical R A, fun _ hI ↦ le_kotheRadical hI,
    (isRadicalSemisimple_iff R _ _).mp (isRadicalSemisimple_quotient_kotheRadical R A)⟩

universe u v in
/-- **Corollary 4.3** (alias `c4_3`): In the variety of Novikov `R`-algebras, the class of r-nil
algebras is a radical class. -/
theorem c4_3 (R : Type v) [CommRing R] :
    IsNovikovRadicalClass R
      (fun (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] ↦ IsRNil A) :=
  kothe_isNovikovRadicalClass R

end EquivalenceAndRadicality

/-! ### 3. Heredity of the Köthe radical (`[P2022]` Lemma 6 & Theorem) -/

section Heredity

/-- Step 1 of Panasenko (`[P2022]`, Lemma 6): if `M : NonAssocIdeal R ↥I` is semiprime, then `M`
is closed under left multiplication by arbitrary elements `a : A`. -/
private lemma mem_of_left_mul_of_isSemiprime {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] {I : NonAssocIdeal R A} {M : NonAssocIdeal R ↥I}
    (hM : M.IsSemiprime) (a : A) (m : ↥M) :
    (⟨a * (m : A), I.mul_mem_left a m.1.2⟩ : ↥I) ∈ M := by
  let f : ↥M →ₗ[R] ↥I :=
    { toFun := fun x ↦ ⟨a * (x : A), I.mul_mem_left a x.1.2⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a (x : A) (y : A))
      map_smul' := fun r x ↦ Subtype.ext (mul_smul_comm r a (x : A)) }
  let U : Submodule R ↥I := M.toSubmodule ⊔ LinearMap.range f
  have hright_M : ∀ u ∈ U, ∀ i : ↥I, u * i ∈ M := by
    intro u hu i
    obtain ⟨u₀, hu₀, u₁, ⟨m₁, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_mul]
    refine M.add_mem (M.mul_mem_right i hu₀) ?_
    have hval : ((f m₁) * i : ↥I) = ⟨a * i.1, I.mul_mem_left a i.2⟩ * m₁.1 :=
      Subtype.ext (LeftNovikovRing.mul_right_comm a (m₁ : A) i.1)
    rw [hval]
    exact M.mul_mem_left _ m₁.2
  have hleft_U : ∀ i : ↥I, ∀ u ∈ U, i * u ∈ U := by
    intro i u hu
    obtain ⟨u₀, hu₀, u₁, ⟨m₁, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
    rw [mul_add]
    refine U.add_mem (Submodule.mem_sup_left (M.mul_mem_left i hu₀)) ?_
    let t₁ : ↥I := ⟨i.1 * a, I.mul_mem_right a i.2⟩ * m₁.1
    let t₂ : ↥I := ⟨a * i.1, I.mul_mem_left a i.2⟩ * m₁.1
    let im : ↥M := ⟨i * m₁.1, M.mul_mem_left i m₁.2⟩
    have hassoc := LeftPreLieRing.assoc_symm a i.1 (m₁ : A)
    simp only [associator_apply] at hassoc
    have hid : i * f m₁ = (t₁ - t₂) + f im := by
      apply Subtype.ext
      change i.1 * (a * (m₁ : A)) =
        ((i.1 * a) * (m₁ : A) - (a * i.1) * (m₁ : A)) + a * (i.1 * (m₁ : A))
      rw [← sub_eq_zero]
      calc
        i.1 * (a * (m₁ : A)) -
            (((i.1 * a) * (m₁ : A) - (a * i.1) * (m₁ : A)) + a * (i.1 * (m₁ : A)))
          = ((a * i.1) * (m₁ : A) - a * (i.1 * (m₁ : A))) -
              ((i.1 * a) * (m₁ : A) - i.1 * (a * (m₁ : A))) := by abel
        _ = 0 := sub_eq_zero.mpr hassoc
    rw [hid]
    refine U.add_mem (Submodule.mem_sup_left (M.sub_mem (M.mul_mem_left _ m₁.2)
      (M.mul_mem_left _ m₁.2))) (Submodule.mem_sup_right ⟨im, rfl⟩)
  let L : NonAssocIdeal R ↥I :=
    { toSubmodule := U
      mul_mem_left' := fun i {_} hx ↦ hleft_U i _ hx
      mul_mem_right' := fun {_} i hx ↦ Submodule.mem_sup_left (hright_M _ hx i) }
  have hLL : L * L ≤ M := NonAssocIdeal.mul_le.mpr fun u hu v _ ↦ hright_M u hu v
  have hLM : L ≤ M := hM.le_of_mul_self_le hLL
  exact hLM (Submodule.mem_sup_right ⟨m, rfl⟩)

/-- Step 2 of Panasenko (`[P2022]`, Lemma 6): if `M : NonAssocIdeal R ↥I` is semiprime, then `M`
is also closed under right multiplication by arbitrary elements `a : A`. -/
private lemma mem_of_right_mul_of_isSemiprime {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] {I : NonAssocIdeal R A} {M : NonAssocIdeal R ↥I}
    (hM : M.IsSemiprime) (a : A) (m : ↥M) :
    (⟨(m : A) * a, I.mul_mem_right a m.1.2⟩ : ↥I) ∈ M := by
  let g : ↥M →ₗ[R] ↥I :=
    { toFun := fun x ↦ ⟨(x : A) * a, I.mul_mem_right a x.1.2⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul (x : A) (y : A) a)
      map_smul' := fun r x ↦ Subtype.ext (smul_mul_assoc r (x : A) a) }
  let V : Submodule R ↥I := M.toSubmodule ⊔ LinearMap.range g
  have hright_M : ∀ u ∈ V, ∀ i : ↥I, u * i ∈ M := by
    intro u hu i
    obtain ⟨u₀, hu₀, u₁, ⟨m₁, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_mul]
    refine M.add_mem (M.mul_mem_right i hu₀) ?_
    let t₁ : ↥I := m₁.1 * ⟨a * i.1, I.mul_mem_left a i.2⟩
    let am₁ : ↥M := ⟨⟨a * (m₁ : A), I.mul_mem_left a m₁.1.2⟩,
      mem_of_left_mul_of_isSemiprime hM a m₁⟩
    let m₁i : ↥M := ⟨m₁.1 * i, M.mul_mem_right i m₁.2⟩
    let t₃ : ↥I := ⟨a * (m₁i : A), I.mul_mem_left a m₁i.1.2⟩
    have ht₃ : t₃ ∈ M := mem_of_left_mul_of_isSemiprime hM a m₁i
    have hassoc := LeftPreLieRing.assoc_symm (m₁ : A) a i.1
    simp only [associator_apply] at hassoc
    have hid : g m₁ * i = t₁ + am₁.1 * i - t₃ := by
      apply Subtype.ext
      change ((m₁ : A) * a) * i.1 =
        (m₁ : A) * (a * i.1) + (a * (m₁ : A)) * i.1 - a * ((m₁ : A) * i.1)
      rw [sub_eq_add_neg, add_assoc]
      have := congrArg (· + (m₁ : A) * (a * i.1)) hassoc
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    rw [hid]
    exact M.sub_mem (M.add_mem (M.mul_mem_right _ m₁.2) (M.mul_mem_right i am₁.2)) ht₃
  have hleft_V : ∀ i : ↥I, ∀ u ∈ V, i * u ∈ V := by
    intro i u hu
    obtain ⟨u₀, hu₀, u₁, ⟨m₁, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
    rw [mul_add]
    refine V.add_mem (Submodule.mem_sup_left (M.mul_mem_left i hu₀)) ?_
    let im₁ : ↥M := ⟨i * m₁.1, M.mul_mem_left i m₁.2⟩
    let m₁i : ↥M := ⟨m₁.1 * i, M.mul_mem_right i m₁.2⟩
    let t₃ : ↥I := m₁.1 * ⟨i.1 * a, I.mul_mem_right a i.2⟩
    have hassoc := LeftPreLieRing.assoc_symm (m₁ : A) i.1 a
    simp only [associator_apply] at hassoc
    have hid : i * g m₁ = g im₁ - g m₁i + t₃ := by
      apply Subtype.ext
      change i.1 * ((m₁ : A) * a) =
        (i.1 * (m₁ : A)) * a - ((m₁ : A) * i.1) * a + (m₁ : A) * (i.1 * a)
      rw [← sub_eq_zero]
      calc
        i.1 * ((m₁ : A) * a) -
            ((i.1 * (m₁ : A)) * a - ((m₁ : A) * i.1) * a + (m₁ : A) * (i.1 * a))
          = ((m₁ : A) * i.1 * a - (m₁ : A) * (i.1 * a)) -
              (i.1 * (m₁ : A) * a - i.1 * ((m₁ : A) * a)) := by abel
        _ = 0 := sub_eq_zero.mpr hassoc
    rw [hid]
    refine V.add_mem (V.sub_mem (Submodule.mem_sup_right ⟨im₁, rfl⟩)
      (Submodule.mem_sup_right ⟨m₁i, rfl⟩)) (Submodule.mem_sup_left (M.mul_mem_right _ m₁.2))
  let K : NonAssocIdeal R ↥I :=
    { toSubmodule := V
      mul_mem_left' := fun i {_} hx ↦ hleft_V i _ hx
      mul_mem_right' := fun {_} i hx ↦ Submodule.mem_sup_left (hright_M _ hx i) }
  have hKK : K * K ≤ M := NonAssocIdeal.mul_le.mpr fun u hu v _ ↦ hright_M u hu v
  have hKM : K ≤ M := hM.le_of_mul_self_le hKK
  exact hKM (Submodule.mem_sup_right ⟨m, rfl⟩)

/-- **Panasenko (`[P2022]`, Lemma 6)**: If `I` is a two-sided ideal of a left Novikov `R`-algebra
`A` and `M : NonAssocIdeal R ↥I` is semiprime (equivalently `↥I ⧸ M` is semiprime), then the
image of `M` in `A` is a two-sided ideal `K` of `A` with `K ≤ I` and `K.comap I.subtype = M`. -/
theorem subideal_ideal_of_isSemiprime {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] {I : NonAssocIdeal R A} {M : NonAssocIdeal R ↥I}
    (hM : M.IsSemiprime) :
    ∃ K : NonAssocIdeal R A, K ≤ I ∧ K.comap I.subtype = M := by
  let K : NonAssocIdeal R A :=
    { carrier := {x : A | ∃ hx : x ∈ I, (⟨x, hx⟩ : ↥I) ∈ M}
      zero_mem' := ⟨I.zero_mem, M.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx, hmx⟩ ⟨hy, hmy⟩
        exact ⟨I.add_mem hx hy, M.add_mem hmx hmy⟩
      smul_mem' := by
        rintro r x ⟨hx, hmx⟩
        exact ⟨I.smul_mem r hx, M.smul_mem r hmx⟩
      mul_mem_left' := by
        rintro a x ⟨hx, hmx⟩
        exact ⟨I.mul_mem_left a hx, mem_of_left_mul_of_isSemiprime hM a ⟨⟨x, hx⟩, hmx⟩⟩
      mul_mem_right' := by
        rintro x a ⟨hx, hmx⟩
        exact ⟨I.mul_mem_right a hx, mem_of_right_mul_of_isSemiprime hM a ⟨⟨x, hx⟩, hmx⟩⟩ }
  refine ⟨K, fun _ hx ↦ hx.1, SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [NonAssocIdeal.mem_comap] at hx
    exact hx.2
  · rw [NonAssocIdeal.mem_comap]
    exact ⟨x.2, hx⟩

/-- For any left Novikov `R`-algebra `A`, the Köthe radical `kotheRadical R A` is a semiprime
ideal (equivalently `A ⧸ kotheRadical R A` is semiprime). -/
theorem isSemiprime_kotheRadical (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] : (kotheRadical R A).IsSemiprime := by
  rw [NonAssocIdeal.isSemiprime_iff_isSemiprime_quotient,
    NonAssocAlg.isSemiprime_iff_forall_isAbelian]
  intro J hJ
  refine (isRadicalSemisimple_iff R _ _).mp
    (isRadicalSemisimple_quotient_kotheRadical R A) J ((isRNil_iff ↥J).mpr fun x ↦ ?_)
  refine (isRNilpotent_iff x).mpr ⟨2, by decide, ?_⟩
  rw [rpow_succ_of_pos x Nat.zero_lt_one, rpow_one]
  exact Subtype.ext ((J.isAbelian_iff_mul_eq_zero.mp hJ) x.1 x.2 x.1 x.2)

/-- Canonical injective non-unital `R`-algebra homomorphism from `J.comap K.subtype` into
`J`. -/
private def comapSubtypeHom {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (K J : NonAssocIdeal R A) : ↥(J.comap K.subtype) →ₙₐ[R] ↥J where
  toFun x := ⟨(x.1 : A), x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

private lemma comapSubtypeHom_injective {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (K J : NonAssocIdeal R A) : Function.Injective (comapSubtypeHom K J) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥J ↦ (z : A)) h))

universe u v in
/-- **Heredity Theorem**: In the variety of Novikov `R`-algebras, the Köthe radical is a
hereditary radical: $\mathcal{K}(I) = I \cap \mathcal{K}(A)$ for every ideal `I` of `A`. -/
theorem kotheRadical_isHereditaryNovikovRadical (R : Type v) [CommRing R] :
    IsHereditaryNovikovRadical R
      (fun (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] ↦ kotheRadical R A) := by
  rw [isHereditaryNovikovRadical_iff]
  intro A _ _ I
  refine le_antisymm ?_ ?_
  · let M : NonAssocIdeal R ↥I := kotheRadical R ↥I
    have hM_semi : M.IsSemiprime := isSemiprime_kotheRadical R ↥I
    obtain ⟨K, hKI, hKM⟩ := subideal_ideal_of_isSemiprime hM_semi
    let φ : ↥K →ₙₐ[R] ↥M :=
      { toFun := fun x ↦ ⟨⟨x.1, hKI x.2⟩, by rw [← hKM]; exact x.2⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥M ↦ (z : A)) h)
    have hK_rnil : IsRNil ↥K := IsRNil.of_injective hφ_inj (isRNil_kotheRadical R ↥I)
    have hK_le : K ≤ kotheRadical R A := le_kotheRadical hK_rnil
    change M ≤ (kotheRadical R A).comap I.subtype
    rw [← hKM]
    exact NonAssocIdeal.comap_mono I.subtype hK_le
  · have h_rnil : IsRNil ↥((kotheRadical R A).comap I.subtype) :=
      IsRNil.of_injective (comapSubtypeHom_injective I (kotheRadical R A))
        (isRNil_kotheRadical R A)
    exact le_kotheRadical h_rnil

/-- Ambient-ideal form of heredity for the Köthe radical: pushing `kotheRadical R ↥I` into `A`
yields `I ⊓ kotheRadical R A`. -/
theorem kotheRadical_map_subtype_eq_inf (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] (I : NonAssocIdeal R A) :
    (kotheRadical R ↥I).map I.subtype = I ⊓ kotheRadical R A := by
  have hher : kotheRadical R ↥I = (kotheRadical R A).comap I.subtype :=
    (isHereditaryNovikovRadical_iff R _).mp (kotheRadical_isHereditaryNovikovRadical R) A I
  rw [hher]
  refine le_antisymm (le_inf ?_ ((NonAssocIdeal.map_le_iff_le_comap I.subtype).mpr le_rfl)) ?_
  · rw [NonAssocIdeal.map_def, NonAssocIdeal.span_le]
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  · intro x hx
    rw [NonAssocIdeal.map_def]
    exact NonAssocIdeal.subset_span ⟨⟨x, hx.1⟩, hx.2, rfl⟩

/-- **Corollary 4.4 (inclusion)**: In every left Novikov `R`-algebra `A`, the Baer radical is
contained in the Köthe radical: $\mathcal{B}(A) \subseteq \mathcal{K}(A)$. -/
theorem baerRadical_le_kotheRadical (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] : baerRadical R A ≤ kotheRadical R A :=
  baerRadical_le_of_isSemiprime (isSemiprime_kotheRadical R A)

/-- **Corollary 4.4 (r-nilness)**: The Baer radical of a left Novikov `R`-algebra is an r-nil
ideal. -/
theorem isRNil_baerRadical (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] : IsRNil ↥(baerRadical R A) := by
  let inc : ↥(baerRadical R A) →ₙₐ[R] ↥(kotheRadical R A) :=
    NonAssocIdeal.inclusion (baerRadical_le_kotheRadical R A)
  have hinj : Function.Injective inc :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(kotheRadical R A) ↦ (z : A)) h)
  exact (isRNil_kotheRadical R A).of_injective hinj

/-- **Corollary 4.4 (`c4_4`)**: The Baer radical of a left Novikov `R`-algebra is an r-nil ideal,
and $\mathcal{B}(A) \subseteq \mathcal{K}(A) = \mathcal{M}(A)$. -/
theorem c4_4 (R A : Type*) [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    IsRNil ↥(baerRadical R A) ∧
      baerRadical R A ≤ kotheRadical R A ∧
      kotheRadical R A = weaklyRightNilpotentRadical R A :=
  ⟨isRNil_baerRadical R A, baerRadical_le_kotheRadical R A,
    kotheRadical_eq_weaklyRightNilpotentRadical R A⟩

end Heredity

/-! ### 4. Structural description of $\mathcal{K}(A)$ (Lemmas 4.6–4.7, Theorem, Corollary) -/

section StructuralDescription

/-- Length of a list whose entries equal `t` or `t + 1` is `count t + count (t + 1)`. -/
private lemma list_length_eq_count_add_count (t : ℕ) (L : List ℕ)
    (hL : ∀ x ∈ L, x = t ∨ x = t + 1) :
    L.length = L.count t + L.count (t + 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' : L.length = L.count t + L.count (t + 1) :=
      ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    rw [List.length_cons, List.count_cons, List.count_cons]
    rcases hL a List.mem_cons_self with rfl | rfl
    · simp [ih']; omega
    · simp [ih']; omega

/-- Pointwise upper bound on a list sum when every entry is bounded by `M`. -/
private lemma list_sum_le_mul_of_mem (L : List ℕ) (M : ℕ) (hL : ∀ x ∈ L, x ≤ M) :
    L.sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (L.length * M) M]
    exact Nat.add_le_add (hL l List.mem_cons_self)
      (ih fun x hx ↦ hL x (List.mem_cons_of_mem l hx))

/-- Pointwise relation `bs[k] = rpow y lbs[k]` implies `lbs.count c ≤ bs.count (rpow y c)`. -/
private lemma count_le_count_map_rpow {A : Type*} [Zero A] [Mul A] [DecidableEq A]
    (y : A) (c : ℕ) :
    ∀ (bs : List A) (lbs : List ℕ) (hlen : bs.length = lbs.length),
      (∀ (k : ℕ) (hk : k < bs.length), bs[k] = rpow y (lbs[k]'(hlen ▸ hk))) →
      lbs.count c ≤ bs.count (rpow y c)
  | [], [], _, _ => by simp
  | b :: bs, l :: lbs, hlen, h => by
    have h0 : b = rpow y l := h 0 (by simp)
    have hlen' : bs.length = lbs.length := by simpa using hlen
    have htail : lbs.count c ≤ bs.count (rpow y c) :=
      count_le_count_map_rpow y c bs lbs hlen' fun k hk ↦ by
        have hk' : k + 1 < (b :: bs).length := by simpa using hk
        simpa using h (k + 1) hk'
    by_cases hlc : l = c
    · subst hlc
      rw [h0, List.count_cons_self, List.count_cons_self]
      omega
    · rw [List.count_cons, List.count_cons]
      have hne : (l == c) = false := beq_false_of_ne hlc
      simp only [hne, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega

/-- **Lemma 4.6**: Let `A` be a left Novikov `R`-algebra and `y : A` be non-r-nilpotent. If every
nonzero two-sided ideal of `A` contains `rpow y t` for some `t > 0`, then
`kotheRadical R A = ⊥`. -/
theorem lem4_6 {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A] {y : A}
    (hy : ¬IsRNilpotent y)
    (hpow : ∀ J : NonAssocIdeal R A, J ≠ ⊥ → ∃ t : ℕ, 0 < t ∧ rpow y t ∈ J) :
    kotheRadical R A = ⊥ := by
  classical
  by_contra hK
  obtain ⟨t, ht, hyt⟩ := hpow (kotheRadical R A) hK
  have hyt1 : rpow y (t + 1) ∈ kotheRadical R A := by
    rw [rpow_succ_of_pos y ht]
    exact (kotheRadical R A).mul_mem_right y hyt
  have hrnil := isRNil_kotheRadical R A
  obtain ⟨m₀, hm₀, hxm₀⟩ := (isRNilpotent_iff _).mp ((isRNil_iff _).mp hrnil ⟨rpow y t, hyt⟩)
  obtain ⟨m₁, hm₁, hxm₁⟩ := (isRNilpotent_iff _).mp ((isRNil_iff _).mp hrnil ⟨rpow y (t + 1), hyt1⟩)
  have hpow₀ : rpow (rpow y t) m₀ = 0 := by
    have hm := map_rpow (kotheRadical R A).subtype ⟨rpow y t, hyt⟩ m₀
    rw [hxm₀, map_zero] at hm
    exact hm.symm
  have hpow₁ : rpow (rpow y (t + 1)) m₁ = 0 := by
    have hm := map_rpow (kotheRadical R A).subtype ⟨rpow y (t + 1), hyt1⟩ m₁
    rw [hxm₁, map_zero] at hm
    exact hm.symm
  let Q : ℕ := max m₀ m₁ + 1
  have hQ_ge₂ : 2 ≤ Q := by omega
  have hQ₀ : ∀ u : A, leftNormedWord u (List.replicate Q (rpow y t)) = 0 := by
    intro u
    have hsplit : List.replicate Q (rpow y t) =
        List.replicate (m₀ + 1) (rpow y t) ++ List.replicate (Q - (m₀ + 1)) (rpow y t) := by
      rw [← List.replicate_add]
      congr 1
      omega
    rw [hsplit, leftNormedWord_append, lem4_1 hm₀ hpow₀ u, leftNormedWord_zero]
  have hQ₁ : ∀ u : A, leftNormedWord u (List.replicate Q (rpow y (t + 1))) = 0 := by
    intro u
    have hsplit : List.replicate Q (rpow y (t + 1)) =
        List.replicate (m₁ + 1) (rpow y (t + 1)) ++
          List.replicate (Q - (m₁ + 1)) (rpow y (t + 1)) := by
      rw [← List.replicate_add]
      congr 1
      omega
    rw [hsplit, leftNormedWord_append, lem4_1 hm₁ hpow₁ u, leftNormedWord_zero]
  let s : ℕ := 2 * (t + 1) * Q
  have hs_pos : 0 < s := by positivity
  have hts : t + 1 < s := by dsimp [s]; nlinarith
  have hw : IsLeftNormedOfLen ({y} : Set A) s (rpow y s) :=
    IsLeftNormedOfLen.singleton_iff.mpr ⟨hs_pos, rfl⟩
  have hmem : rpow y s ∈ (⊥ : AddSubgroup A) := by
    refine (AddSubgroup.closure_le _).mpr (fun z hz ↦ ?_) (lem3_2 ht hts hw)
    rw [SetLike.mem_coe, AddSubgroup.mem_bot]
    rcases (isBoundedDecomposition_iff _ _ _ _ _ _ _).mp hz with
      ⟨a, bs, la, lbs, hlen, _, hla2, _, hbs, hsum, rfl⟩
    have hlbs_mem : ∀ l ∈ lbs, l = t ∨ l = t + 1 := by
      intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
      obtain ⟨hl1, hl2, _⟩ := hbs k (hlen.symm ▸ hk)
      omega
    have hlbs_sum : lbs.sum ≤ lbs.length * (t + 1) :=
      list_sum_le_mul_of_mem lbs (t + 1) fun l hl ↦ by
        rcases hlbs_mem l hl with rfl | rfl <;> omega
    have hlen_ge : 2 * Q - 1 ≤ lbs.length := by
      have hmul : 2 * (t + 1) * Q ≤ (lbs.length + 1) * (t + 1) := by
        calc
          2 * (t + 1) * Q = s := rfl
          _ = la + lbs.sum := hsum.symm
          _ ≤ (t + 1) + lbs.length * (t + 1) := Nat.add_le_add hla2 hlbs_sum
          _ = (lbs.length + 1) * (t + 1) := by ring
      have h2Q : 2 * Q ≤ lbs.length + 1 := by nlinarith
      omega
    have hcnt_sum : lbs.length = lbs.count t + lbs.count (t + 1) :=
      list_length_eq_count_add_count t lbs hlbs_mem
    have hbs_rpow : ∀ (k : ℕ) (hk : k < bs.length),
        bs[k] = rpow y (lbs[k]'(hlen ▸ hk)) := fun k hk ↦
      (IsLeftNormedOfLen.singleton_iff.mp (hbs k hk).2.2).2
    rcases (by omega : Q ≤ lbs.count t ∨ Q ≤ lbs.count (t + 1)) with hct | hct1
    · have hbc : Q ≤ bs.count (rpow y t) :=
        hct.trans (count_le_count_map_rpow y t bs lbs hlen hbs_rpow)
      obtain ⟨rest, hperm⟩ := perm_replicate_append_of_le_count Q bs hbc
      rw [leftNormedWord_perm hperm, leftNormedWord_append, hQ₀ a, leftNormedWord_zero]
    · have hbc : Q ≤ bs.count (rpow y (t + 1)) :=
        hct1.trans (count_le_count_map_rpow y (t + 1) bs lbs hlen hbs_rpow)
      obtain ⟨rest, hperm⟩ := perm_replicate_append_of_le_count Q bs hbc
      rw [leftNormedWord_perm hperm, leftNormedWord_append, hQ₁ a, leftNormedWord_zero]
  exact hy ((isRNilpotent_iff y).mpr ⟨s, hs_pos, AddSubgroup.mem_bot.mp hmem⟩)

/-- Semisimple formulation of **Lemma 4.6**: under the same hypotheses, `A` is
$\mathcal{K}$-semisimple. -/
theorem isRadicalSemisimple_of_forall_ideal_contains_rpow {R A : Type*} [CommRing R]
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] {y : A} (hy : ¬IsRNilpotent y)
    (hpow : ∀ J : NonAssocIdeal R A, J ≠ ⊥ → ∃ t : ℕ, 0 < t ∧ rpow y t ∈ J) :
    IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) A :=
  (kotheRadical_eq_bot_iff_isRadicalSemisimple R A).mp (lem4_6 hy hpow)

/-- If `x^p * x^p = 0` (`p > 0`) in a left Novikov ring, then `x^m * x^p = 0` for all `m ≥ p`. -/
private lemma rpow_mul_rpow_eq_zero_of_le {A : Type*} [LeftNovikovRing A] {x : A} {p m : ℕ}
    (hp : 0 < p) (hpp : rpow x p * rpow x p = 0) (hpm : p ≤ m) :
    rpow x m * rpow x p = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpm
  rw [← leftNormedWord_rpow_replicate x hp d, ← leftNormedWord_concat,
    leftNormedWord_perm (List.perm_append_singleton (rpow x p) (List.replicate d x)),
    leftNormedWord_cons, hpp, leftNormedWord_zero]

/-- **Lemma 4.7 (`[P2026]`)**: If `(x^n)^2 = (x^{n+1})^2 = 0` for some `n > 0` in a left Novikov
ring, then `x^{2n+2} = 0`. -/
theorem lem4_7 {A : Type*} [LeftNovikovRing A] {x : A} {n : ℕ} (hn : 0 < n)
    (hn1 : rpow x n * rpow x n = 0) (hn2 : rpow x (n + 1) * rpow x (n + 1) = 0) :
    rpow x (2 * n + 2) = 0 := by
  by_cases hn_one : n = 1
  · subst hn_one
    have hx2 : rpow x 2 = 0 := by
      rw [rpow_succ_of_pos x Nat.zero_lt_one, rpow_one]
      simpa using hn1
    exact rpow_eq_zero_of_le (by decide) hx2 (by decide)
  · have hn_ge₂ : 2 ≤ n := by omega
    have hw : IsLeftNormedOfLen ({x} : Set A) (2 * n + 2) (rpow x (2 * n + 2)) :=
      IsLeftNormedOfLen.singleton_iff.mpr ⟨by omega, rfl⟩
    have hmem : rpow x (2 * n + 2) ∈ (⊥ : AddSubgroup A) := by
      refine (AddSubgroup.closure_le _).mpr (fun z hz ↦ ?_) (lem3_25 hn (by omega) hw)
      rw [SetLike.mem_coe, AddSubgroup.mem_bot]
      rcases (isBoundedDecomposition_iff _ _ _ _ _ _ _).mp hz with
        ⟨a, bs, la, lbs, hlen, hla1, hla2, ha, hbs, hsum, rfl⟩
      obtain ⟨_, rfl⟩ := IsLeftNormedOfLen.singleton_iff.mp ha
      rcases bs with _ | ⟨b, bs'⟩
      · have hnil : lbs = [] := List.eq_nil_of_length_eq_zero hlen.symm
        rw [hnil] at hsum
        simp at hsum
        omega
      · have hlb0 := hbs 0 (by simp)
        obtain ⟨_, hb0⟩ := IsLeftNormedOfLen.singleton_iff.mp hlb0.2.2
        have hb : b = rpow x (lbs[0]'(by rw [← hlen]; simp)) := by simpa using hb0
        have hzero : rpow x la * b = 0 := by
          rw [hb]
          rcases bs' with _ | ⟨b₁, bs''⟩
          · have hlen_lbs : lbs.length = 1 := by simpa using hlen.symm
            rcases lbs with _ | ⟨l₀, lbs'⟩
            · simp at hlen_lbs
            · rcases lbs' with _ | ⟨_, _⟩
              · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
                have hlb0_1 : n ≤ l₀ := by simpa using hlb0.1
                have hlb0_2 : l₀ ≤ n + 1 := by simpa using hlb0.2.1
                have hla_ge : n + 1 ≤ la := by omega
                have hl0_eq : l₀ = n ∨ l₀ = n + 1 := by omega
                rcases hl0_eq with rfl | rfl
                · exact rpow_mul_rpow_eq_zero_of_le hn hn1 hla1
                · exact rpow_mul_rpow_eq_zero_of_le (by omega) hn2 hla_ge
              · simp at hlen_lbs
          · have hlen_lbs : 2 ≤ lbs.length := by
              rw [← hlen]
              simp
            rcases lbs with _ | ⟨l₀, lbs'⟩
            · simp at hlen_lbs
            · rcases lbs' with _ | ⟨l₁, lbs''⟩
              · simp at hlen_lbs
              · have hlb1 := hbs 1 (by simp)
                have hlb0_1 : n ≤ l₀ := by simpa using hlb0.1
                have hlb1_1 : n ≤ l₁ := by simpa using hlb1.1
                simp only [List.sum_cons] at hsum
                have hn_eq : n = 2 := by omega
                have hla_eq : la = n := by omega
                have hl₀_eq : l₀ = n := by omega
                rw [hla_eq, hl₀_eq]
                exact hn1
        rw [leftNormedWord_cons, hzero, leftNormedWord_zero]
    exact AddSubgroup.mem_bot.mp hmem

/-- The Köthe radical is contained in every ideal whose quotient is $\mathcal{K}$-semisimple. -/
private lemma kotheRadical_le_of_isRadicalSemisimple {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] {I : NonAssocIdeal R A}
    (hsemi : IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ I)) :
    kotheRadical R A ≤ I := by
  let q := NonAssocIdeal.Quotient.mk I
  let K : NonAssocIdeal R (A ⧸ I) := (kotheRadical R A).map q
  let q' : ↥(kotheRadical R A) →ₙₐ[R] ↥K :=
    { toFun := fun x ↦ ⟨q x.1,
        (NonAssocIdeal.mem_map_iff_of_surjective q (NonAssocIdeal.Quotient.mk_surjective I)).mpr
          ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero q)
      map_add' := fun _ _ ↦ Subtype.ext (map_add q _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul q _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul q _ _) }
  have hq'_surj : Function.Surjective q' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ :=
      (NonAssocIdeal.mem_map_iff_of_surjective q (NonAssocIdeal.Quotient.mk_surjective I)).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hK_rnil : IsRNil ↥K := IsRNil.map_of_surjective hq'_surj (isRNil_kotheRadical R A)
  have hK_bot : K = ⊥ := (isRadicalSemisimple_iff R _ _).mp hsemi K hK_rnil
  rw [← NonAssocIdeal.Quotient.ker_mk I, ← NonAssocIdeal.comap_bot_eq_ker,
    ← NonAssocIdeal.map_le_iff_le_comap]
  exact hK_bot.le

/-- Any ideal containing `rpow y m` (`m > 0`) contains `rpow y k` for all `k ≥ m`. -/
private lemma rpow_mem_of_le {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {I : NonAssocIdeal R A} {y : A} {m k : ℕ} (hm : 0 < m) (hym : rpow y m ∈ I) (hmk : m ≤ k) :
    rpow y k ∈ I := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [← leftNormedWord_rpow_replicate y hm d]
  exact leftNormedWord_mem_of_mem hym (List.replicate d y)

/-- **Structural description of $\mathcal{K}(A)$** (in terms of `NonAssocIdeal.IsPrime`):
`kotheRadical R A` equals the intersection of all prime ideals `I` with `A ⧸ I`
$\mathcal{K}$-semisimple. -/
theorem kotheRadical_eq_sInf_isPrime_semisimple (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] :
    kotheRadical R A =
      sInf {I : NonAssocIdeal R A |
        I.IsPrime ∧ IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ I)} := by
  refine le_antisymm ?_ ?_
  · exact le_sInf fun I hI ↦ kotheRadical_le_of_isRadicalSemisimple hI.2
  · intro x hx_sInf
    by_contra hx_not
    let J : NonAssocIdeal R A := NonAssocIdeal.span (R := R) ({x} : Set A)
    have hJ_not : ¬(J ≤ kotheRadical R A) :=
      fun hle ↦ hx_not (hle (NonAssocIdeal.subset_span (by simp)))
    have hJ_rnil : ¬IsRNil ↥J := fun hr ↦ hJ_not (le_kotheRadical hr)
    rw [isRNil_iff] at hJ_rnil
    push Not at hJ_rnil
    obtain ⟨y₀, hy₀⟩ := hJ_rnil
    let y : A := y₀.1
    have hyJ : y ∈ J := y₀.2
    have hy_not : ¬IsRNilpotent y := by
      intro hy_ex
      obtain ⟨n, hn, hyn⟩ := (isRNilpotent_iff y).mp hy_ex
      apply hy₀
      refine (isRNilpotent_iff y₀).mpr ⟨n, hn, J.subtype_injective ?_⟩
      rw [map_rpow, map_zero]
      exact hyn
    let S : Set (NonAssocIdeal R A) :=
      {P : NonAssocIdeal R A | ∀ k : ℕ, 0 < k → rpow y k ∉ P}
    have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∃ ub ∈ S, ∀ P ∈ C, P ≤ ub := by
      intro C hCS hC_chain
      by_cases hC_empty : C = ∅
      · subst hC_empty
        refine ⟨⊥, fun k hk hmem ↦ ?_, fun _ hP ↦ by simp at hP⟩
        exact hy_not ((isRNilpotent_iff y).mpr ⟨k, hk, NonAssocIdeal.mem_bot.mp hmem⟩)
      · have hC_ne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_empty
        refine ⟨sSup C, fun k hk hmem ↦ ?_, fun _ hP ↦ le_sSup hP⟩
        obtain ⟨P, hPC, hkP⟩ :=
          (NonAssocIdeal.mem_sSup_of_directed hC_ne hC_chain.directedOn).mp hmem
        exact hCS hPC k hk hkP
    obtain ⟨I, hI_max⟩ := zorn_le₀ S hchain
    have hI_mem : ∀ k : ℕ, 0 < k → rpow y k ∉ I := hI_max.prop
    have hxI : x ∉ I := by
      intro hxI
      have hJI : J ≤ I := NonAssocIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hxI)
      exact hI_mem 1 Nat.zero_lt_one (by simpa using hJI hyJ)
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      apply hI_mem 1 Nat.zero_lt_one
      rw [htop]
      exact NonAssocIdeal.mem_top
    have hI_prime : I.IsPrime := by
      refine (NonAssocIdeal.isPrime_iff I).mpr ⟨hI_ne_top, fun J₁ J₂ hprod ↦ ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨hJ₁, hJ₂⟩ := hcon
      have hsup₁_not : I ⊔ J₁ ∉ S := by
        intro hmem
        exact hJ₁ ((hI_max.le_of_ge hmem le_sup_left).trans' le_sup_right)
      have hsup₂_not : I ⊔ J₂ ∉ S := by
        intro hmem
        exact hJ₂ ((hI_max.le_of_ge hmem le_sup_left).trans' le_sup_right)
      simp only [S, Set.mem_ofPred_eq, not_forall, not_not] at hsup₁_not hsup₂_not
      obtain ⟨m₁, hm₁, hym₁⟩ := hsup₁_not
      obtain ⟨m₂, hm₂, hym₂⟩ := hsup₂_not
      let m : ℕ := max m₁ m₂
      have hm : 0 < m := lt_of_lt_of_le hm₁ (le_max_left m₁ m₂)
      have hmul_le : (I ⊔ J₁) * (I ⊔ J₂) ≤ I := by
        rw [NonAssocIdeal.sup_mul, NonAssocIdeal.mul_sup, NonAssocIdeal.mul_sup]
        exact sup_le (sup_le NonAssocIdeal.mul_le_left NonAssocIdeal.mul_le_left)
          (sup_le NonAssocIdeal.mul_le_right hprod)
      have hm_1 : rpow y m ∈ I ⊔ J₁ := rpow_mem_of_le hm₁ hym₁ (le_max_left m₁ m₂)
      have hm_2 : rpow y m ∈ I ⊔ J₂ := rpow_mem_of_le hm₂ hym₂ (le_max_right m₁ m₂)
      have hm1_1 : rpow y (m + 1) ∈ I ⊔ J₁ :=
        rpow_mem_of_le hm₁ hym₁ ((le_max_left m₁ m₂).trans (Nat.le_succ m))
      have hm1_2 : rpow y (m + 1) ∈ I ⊔ J₂ :=
        rpow_mem_of_le hm₂ hym₂ ((le_max_right m₁ m₂).trans (Nat.le_succ m))
      have hsq1 : rpow y m * rpow y m ∈ I := hmul_le (NonAssocIdeal.mul_mem_mul hm_1 hm_2)
      have hsq2 : rpow y (m + 1) * rpow y (m + 1) ∈ I :=
        hmul_le (NonAssocIdeal.mul_mem_mul hm1_1 hm1_2)
      let ybar : A ⧸ I := NonAssocIdeal.Quotient.mk I y
      have hq1 : rpow ybar m * rpow ybar m = 0 := by
        rw [← map_rpow, ← map_mul]
        exact NonAssocIdeal.Quotient.mk_eq_zero_iff.mpr hsq1
      have hq2 : rpow ybar (m + 1) * rpow ybar (m + 1) = 0 := by
        rw [← map_rpow, ← map_mul]
        exact NonAssocIdeal.Quotient.mk_eq_zero_iff.mpr hsq2
      have hq2m2 : rpow ybar (2 * m + 2) = 0 := lem4_7 hm hq1 hq2
      rw [← map_rpow, NonAssocIdeal.Quotient.mk_eq_zero_iff] at hq2m2
      exact hI_mem (2 * m + 2) (by omega) hq2m2
    have hI_semi : IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ I) := by
      let ybar : A ⧸ I := NonAssocIdeal.Quotient.mk I y
      have hybar_not : ¬IsRNilpotent ybar := by
        intro hybar_ex
        obtain ⟨k, hk, hxk⟩ := (isRNilpotent_iff ybar).mp hybar_ex
        rw [← map_rpow, NonAssocIdeal.Quotient.mk_eq_zero_iff] at hxk
        exact hI_mem k hk hxk
      refine isRadicalSemisimple_of_forall_ideal_contains_rpow hybar_not fun L hL ↦ ?_
      let K : NonAssocIdeal R A := L.comap (NonAssocIdeal.Quotient.mk I)
      have hIK : I ≤ K := by
        rw [← NonAssocIdeal.Quotient.ker_mk I, ← NonAssocIdeal.comap_bot_eq_ker]
        exact NonAssocIdeal.comap_mono _ bot_le
      have hIK_ne : I ≠ K := by
        intro hEq
        apply hL
        rw [← NonAssocIdeal.map_comap_of_surjective _ (NonAssocIdeal.Quotient.mk_surjective I) L]
        change K.map (NonAssocIdeal.Quotient.mk I) = ⊥
        rw [← hEq, ← le_bot_iff, NonAssocIdeal.map_le_iff_le_comap,
          NonAssocIdeal.comap_bot_eq_ker, NonAssocIdeal.Quotient.ker_mk]
      have hK_not : K ∉ S := fun hmem ↦ hIK_ne (le_antisymm hIK (hI_max.le_of_ge hmem hIK))
      simp only [S, Set.mem_ofPred_eq, not_forall, not_not] at hK_not
      obtain ⟨t, ht, hytK⟩ := hK_not
      refine ⟨t, ht, ?_⟩
      rw [← map_rpow]
      exact NonAssocIdeal.mem_comap.mp hytK
    have hI_in : I ∈ {I : NonAssocIdeal R A |
        I.IsPrime ∧ IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ I)} :=
      ⟨hI_prime, hI_semi⟩
    exact hxI (sInf_le hI_in hx_sInf)

/-- **Structural description of $\mathcal{K}(A)$** (in terms of `NonAssocAlg.IsPrime`):
`kotheRadical R A` equals the intersection of all ideals `I` with `A ⧸ I` prime and
$\mathcal{K}$-semisimple. -/
theorem kotheRadical_eq_sInf_prime_semisimple (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] :
    kotheRadical R A =
      sInf {I : NonAssocIdeal R A |
        NonAssocAlg.IsPrime R (A ⧸ I) ∧ IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ I)} := by
  refine le_antisymm ?_ ?_
  · exact le_sInf fun I hI ↦ kotheRadical_le_of_isRadicalSemisimple hI.2
  · rw [kotheRadical_eq_sInf_isPrime_semisimple R A]
    exact sInf_le_sInf fun I ⟨hP, hS⟩ ↦
      ⟨(NonAssocIdeal.isPrime_iff_isPrime_quotient I).mp hP, hS⟩

/-- **Corollary (Subdirect product decomposition)**: Every $\mathcal{K}$-semisimple left Novikov
`R`-algebra embeds as a subdirect product of prime $\mathcal{K}$-semisimple left Novikov
`R`-algebras (indexed by prime ideals `I` with `A ⧸ I` $\mathcal{K}$-semisimple). -/
theorem kotheSemisimple_subdirectProduct {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] (h : IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) A) :
    NonAssocAlg.IsSubdirectProduct R
      (NonAssocAlg.piQuotientHom
        (fun I : {I : NonAssocIdeal R A //
          I.IsPrime ∧ IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ I)} ↦ I.1)) := by
  refine NonAssocAlg.isSubdirectProduct_piQuotientHom ?_
  rw [← (kotheRadical_eq_bot_iff_isRadicalSemisimple R A).mpr h,
    kotheRadical_eq_sInf_isPrime_semisimple R A]
  refine SetLike.ext fun x ↦ ?_
  simp only [NonAssocIdeal.mem_iInf, NonAssocIdeal.mem_sInf, Set.mem_ofPred_eq, Subtype.forall]

/-- **Corollary (Subdirect product decomposition, `NonAssocAlg.IsPrime` index variant)**: Every
$\mathcal{K}$-semisimple left Novikov `R`-algebra embeds as a subdirect product of quotients `A ⧸ I`
with `NonAssocAlg.IsPrime R (A ⧸ I)` and `A ⧸ I` $\mathcal{K}$-semisimple. -/
theorem kotheSemisimple_subdirectProduct' {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] (h : IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) A) :
    NonAssocAlg.IsSubdirectProduct R
      (NonAssocAlg.piQuotientHom
        (fun I : {I : NonAssocIdeal R A //
          NonAssocAlg.IsPrime R (A ⧸ I) ∧
            IsRadicalSemisimple R (fun B _ _ ↦ IsRNil B) (A ⧸ I)} ↦ I.1)) := by
  refine NonAssocAlg.isSubdirectProduct_piQuotientHom ?_
  rw [← (kotheRadical_eq_bot_iff_isRadicalSemisimple R A).mpr h,
    kotheRadical_eq_sInf_prime_semisimple R A]
  refine SetLike.ext fun x ↦ ?_
  simp only [NonAssocIdeal.mem_iInf, NonAssocIdeal.mem_sInf, Set.mem_ofPred_eq, Subtype.forall]

end StructuralDescription

end Papers.arxiv_2610_36903
