module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_22424.FryingPan
public import Papers.arxiv_2608_22424.GeneralLattices

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multiplicative Preimage Lattices, Congruences, and `\label{thm:iplX}` on `ℕ+`

Multiplicative preimage lattices, valuation and powers-of-two congruences/morphisms, and the
characterization of multiplicative congruence-preserving functions on `ℕ+` (`\label{ss:Ntimes}`,
`FuturTCSrevArxiv.tex`, lines 1950–2194) of Cégielski and Guessarian (`arXiv:2608.22424v1`) under
standard Lean axioms: `\label{NX}`(2), the `{2^n 5^p}` and `{1, 2, 4, 5, 10, 20}` examples,
`\label{r:morphimes+xbis}` (`valSetCong`, `valSetCongNat`, `primePartHom`, `primePartNatHom`,
uncountability vs. countability, `powTwoRel`, `isPowTwoZMod2Hom`, `powTwoIndicatorCong`,
`oddPartCongNat`), and `\label{thm:iplX}` (`(ii) → (i)` via stable preorder preservation).

Errata: (1) Bounded `preimageLattice` includes `Set.univ`, omitted in `\label{NX}`(2) and the
examples (`{2^n 5^p}` and `{1, 2, 4, 5, 10, 20}`), and the divisor list also omits
`{1, 2, 4, 5, 10}`. (2) `powTwoRel` fails `×`-stability (`2 ~ 4`, `3 ~ 3`, `6 ≁ 12`); sharp
repairs are `powTwoIndicatorCong` and `oddPartCongNat`.
-/

public section
namespace Papers.arxiv_2608_22424
open FirstOrder FirstOrder.Language

/-! ### Exact division lattices -/
section ExactDivisionLattice
/-- Exact division of sets in `ℕ+`: `exactDivSet L a = { x : ℕ+ | a * x ∈ L }`. -/
def exactDivSet (L : Set ℕ+) (a : ℕ+) : Set ℕ+ := { x : ℕ+ | a * x ∈ L }
theorem exactDivSet_def (L : Set ℕ+) (a : ℕ+) :
    exactDivSet L a = { x : ℕ+ | a * x ∈ L } := by rfl
@[simp, grind =] theorem mem_exactDivSet {L : Set ℕ+} {a x : ℕ+} :
    x ∈ exactDivSet L a ↔ a * x ∈ L := Iff.rfl
theorem preimage_mul_left_eq_exactDivSet (L : Set ℕ+) (a : ℕ+) :
    (fun x : ℕ+ ↦ a * x) ⁻¹' L = exactDivSet L a := by rfl
theorem exactDivSet_mem_preimageLattice {L X : Set ℕ+}
    (hX : X ∈ preimageLattice mulLanguage L) (a : ℕ+) :
    exactDivSet X a ∈ preimageLattice mulLanguage L :=
  preimage_mem_preimageLattice (algFreezeClosure_mulLanguage_pnat ▸ ⟨a, rfl⟩) hX
theorem preimageLattice_mulLanguage_pnat_le {L : Set ℕ+} {M : BoundedSublattice (Set ℕ+)}
    (hL : L ∈ M) (hcl : ∀ (a : ℕ+) {X : Set ℕ+}, X ∈ M → exactDivSet X a ∈ M) :
    (preimageLattice mulLanguage L : Set (Set ℕ+)) ⊆ M :=
  preimageLattice_le hL fun _ hγ ↦ let ⟨a, ha⟩ := algFreezeClosure_mulLanguage_pnat ▸ hγ
    ha ▸ isClosedPreimage_iff.mpr fun X hX ↦ preimage_mul_left_eq_exactDivSet X a ▸ hcl a hX

/-- DNF characterization of `preimageLattice mulLanguage L` on `ℕ+`. -/
theorem mem_preimageLattice_mulLanguage_pnat_iff {L X : Set ℕ+} :
    X ∈ preimageLattice mulLanguage L ↔
      ∃ F : Finset (Finset ℕ+), X = ⋃ Γ ∈ F, ⋂ a ∈ Γ, exactDivSet L a := by
  classical refine ⟨fun hX ↦ ?_, fun ⟨F, hF⟩ ↦ hF ▸ mem_preimageLattice_iff_dnf.mpr
    ⟨F.image (Finset.image (· * ·)), fun _ h1 _ h2 ↦
      let ⟨_, _, h3⟩ := Finset.mem_image.mp h1; let ⟨a, _, h4⟩ := Finset.mem_image.mp (h3 ▸ h2)
      algFreezeClosure_mulLanguage_pnat ▸ ⟨a, h4.symm⟩, by ext; simp⟩⟩
  obtain ⟨F, hF, rfl⟩ := mem_preimageLattice_iff_dnf.mp hX
  refine ⟨F.image (Finset.image (· 1)), Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, mem_exactDivSet]
  refine ⟨fun ⟨Γ, h1, h2⟩ ↦ ⟨_, Finset.mem_image_of_mem _ h1, fun a ha ↦ ?_⟩,
    fun ⟨_, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, rfl⟩ := algFreezeClosure_mulLanguage_pnat ▸ hF Γ h1 γ hγ; simpa using h2 _ hγ
  · obtain ⟨Γ, hΓF, rfl⟩ := Finset.mem_image.mp h1; refine ⟨Γ, hΓF, fun γ hγ ↦ ?_⟩
    obtain ⟨b, rfl⟩ := algFreezeClosure_mulLanguage_pnat ▸ hF Γ hΓF γ hγ
    simpa using h2 b (Finset.mem_image.mpr ⟨_, hγ, mul_one b⟩)

/-- Non-`Set.univ` elements of `preimageLattice mulLanguage {c}` divide `c`. -/
theorem mem_preimageLattice_mulLanguage_pnat_singleton_dvd {c : ℕ+} {X : Set ℕ+}
    (hX : X ∈ preimageLattice mulLanguage ({c} : Set ℕ+)) (hnu : X ≠ Set.univ) :
    ∀ x ∈ X, x ∣ c := by
  obtain ⟨F, rfl⟩ := mem_preimageLattice_mulLanguage_pnat_iff.mp hX; intro x hx
  simp only [Set.mem_iUnion, Set.mem_iInter, mem_exactDivSet, Set.mem_singleton_iff] at hx
  rcases hx with ⟨Γ, hΓF, hΓ⟩; rcases Γ.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact absurd (Set.eq_univ_iff_forall.mpr fun _ ↦ Set.mem_iUnion₂.mpr ⟨∅, hΓF, by simp⟩) hnu
  · exact ⟨a, mul_comm x a ▸ (hΓ a ha).symm⟩
theorem univ_mem_preimageLattice_mulLanguage_pnat_and_not_dvd (c : ℕ+) :
    (Set.univ : Set ℕ+) ∈ preimageLattice mulLanguage ({c} : Set ℕ+) ∧
      ∃ x ∈ (Set.univ : Set ℕ+), ¬ x ∣ c :=
  ⟨(preimageLattice mulLanguage {c}).top_mem, c + c, Set.mem_univ _,
    fun h ↦ not_le_of_gt (PNat.lt_add_right c c) (PNat.le_of_dvd h)⟩
end ExactDivisionLattice

/-! ### Concrete Example 4.20: `{2^n 5^p}` and `{1, 2, 4, 5, 10, 20}` -/
section ConcreteExamples
/-- The set `{2^n * 5^p | n, p ∈ ℕ}` inside `ℕ+`. -/
def powTwoFiveSet : Set ℕ+ := { x : ℕ+ | ∃ n p : ℕ, (x : ℕ) = 2 ^ n * 5 ^ p }
theorem powTwoFiveSet_def :
    powTwoFiveSet = { x : ℕ+ | ∃ n p : ℕ, (x : ℕ) = 2 ^ n * 5 ^ p } := by rfl
@[simp, grind =] theorem mem_powTwoFiveSet {x : ℕ+} :
    x ∈ powTwoFiveSet ↔ ∃ n p : ℕ, (x : ℕ) = 2 ^ n * 5 ^ p := Iff.rfl
private lemma mem_powTwoFive_dvd {u : ℕ+} {N P : ℕ} (hd : (u : ℕ) ∣ 2 ^ N * 5 ^ P) :
    u ∈ powTwoFiveSet := by
  have h25 (a b : ℕ) : 2 ^ a * 5 ^ b ≠ 0 := by simp
  refine ⟨(u : ℕ).factorization 2, (u : ℕ).factorization 5,
    Nat.eq_of_factorization_eq u.ne_zero (h25 _ _) fun q ↦ ?_⟩
  have hq := (Nat.factorization_le_iff_dvd u.ne_zero (h25 N P)).mpr hd q
  have h5 : Nat.Prime 5 := by decide
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ h5.ne_zero),
    Nat.prime_two.factorization_pow, h5.factorization_pow] at hq ⊢
  simp only [Finsupp.add_apply, Finsupp.single_apply] at hq ⊢
  rcases eq_or_ne 2 q with rfl | h2; · simp
  · rcases eq_or_ne 5 q with rfl | h5q; · simp
    · simp only [h2, ↓reduceIte, h5q, add_zero, Nat.le_zero_eq] at hq; simp [h2, h5q, hq]
/-- Exact quotient formula and bounded preimage lattice for `powTwoFiveSet`. -/
theorem exactDivSet_powTwoFiveSet (a : ℕ+) :
    (a ∈ powTwoFiveSet → exactDivSet powTwoFiveSet a = powTwoFiveSet) ∧
      (a ∉ powTwoFiveSet → exactDivSet powTwoFiveSet a = ∅) :=
  ⟨fun ⟨n₀, p₀, ha'⟩ ↦ Set.ext fun _ ↦
    ⟨fun ⟨_, _, h⟩ ↦ mem_powTwoFive_dvd ⟨a, by rw [← h, PNat.mul_coe, mul_comm]⟩,
     fun ⟨n, p, hx⟩ ↦ ⟨n₀ + n, p₀ + p, by rw [PNat.mul_coe, ha', hx, pow_add, pow_add]; ring⟩⟩,
   fun ha ↦ Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, _, h⟩ ↦
     ha (mem_powTwoFive_dvd ⟨x, by rw [← h, PNat.mul_coe]⟩)⟩
theorem three_notMem_powTwoFiveSet : (3 : ℕ+) ∉ powTwoFiveSet := fun ⟨_, _, h3⟩ ↦ by
  rcases (by decide : Nat.Prime 3).dvd_mul.mp (by rw [← h3]; simp) with h | h <;>
    have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h <;> omega
theorem preimageLattice_mulLanguage_powTwoFiveSet :
    (preimageLattice mulLanguage powTwoFiveSet : Set (Set ℕ+)) =
      {∅, powTwoFiveSet, Set.univ} := by
  let M : BoundedSublattice (Set ℕ+) :=
    { carrier := {∅, powTwoFiveSet, Set.univ}
      supClosed' := by rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> simp
      infClosed' := by rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> simp
      bot_mem' := Or.inl rfl, top_mem' := Or.inr (Or.inr rfl) }
  refine Set.Subset.antisymm (preimageLattice_mulLanguage_pnat_le (M := M) (Or.inr (Or.inl rfl))
    fun a _ ↦ ?_) (by rintro _ (rfl | rfl | rfl); exacts [(preimageLattice _ _).bot_mem,
      self_mem_preimageLattice _ _, (preimageLattice _ _).top_mem])
  rintro (rfl | rfl | rfl); · exact Or.inl (by ext; simp)
  · by_cases ha : a ∈ powTwoFiveSet
    · rw [(exactDivSet_powTwoFiveSet a).1 ha]; exact Set.mem_insert_of_mem _ (Or.inl rfl)
    · rw [(exactDivSet_powTwoFiveSet a).2 ha]; exact M.bot_mem
  · exact Or.inr (Or.inr (by ext; simp))
/-- The set `twentyDivSet = {1, 2, 4, 5, 10, 20}` of divisors of `20` in `ℕ+`. -/
def twentyDivSet : Set ℕ+ := {1, 2, 4, 5, 10, 20}
theorem twentyDivSet_def : twentyDivSet = {1, 2, 4, 5, 10, 20} := by rfl
@[simp, grind =] theorem mem_twentyDivSet_iff_dvd {x : ℕ+} : x ∈ twentyDivSet ↔ x ∣ 20 := by
  rw [twentyDivSet_def, PNat.dvd_iff]
  refine ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide, fun h ↦ ?_⟩
  have hle : (x : ℕ) ≤ 20 := Nat.le_of_dvd (by decide) h
  have hx := ((by decide : ∀ k : Fin 21, k.1 ≠ 0 →
    (k.1 ∣ 20 ↔ k.1 ∈ ({1, 2, 4, 5, 10, 20} : Finset ℕ))) ⟨x, by omega⟩ x.ne_zero).mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h | h <;> simp [← PNat.coe_inj, h]
/-- Exact quotient table and bounded preimage lattice for `twentyDivSet`. -/
theorem exactDivSet_twentyDivSet :
    exactDivSet twentyDivSet 1 = {1, 2, 4, 5, 10, 20} ∧
    exactDivSet twentyDivSet 2 = {1, 2, 5, 10} ∧ exactDivSet twentyDivSet 4 = {1, 5} ∧
    exactDivSet twentyDivSet 5 = {1, 2, 4} ∧ exactDivSet twentyDivSet 10 = {1, 2} ∧
    exactDivSet twentyDivSet 20 = {1} ∧
    (∀ a : ℕ+, a ∉ twentyDivSet → exactDivSet twentyDivSet a = ∅) := by
  have qeq (m : ℕ+) (F : Finset ℕ+) (hF : ∀ y ∈ F, (y : ℕ) ≤ 20)
      (hc : ∀ k : Fin 21, k.1 ≠ 0 → ((m : ℕ) * k.1 ∣ 20 ↔ k.1.toPNat' ∈ F)) :
      exactDivSet twentyDivSet m = (F : Set ℕ+) := Set.ext fun x ↦ by
    simp only [Finset.mem_coe, mem_exactDivSet, mem_twentyDivSet_iff_dvd, PNat.dvd_iff,
      PNat.mul_coe]
    refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
    · have hle : (x : ℕ) ≤ 20 := le_trans (Nat.le_mul_of_pos_left x m.pos)
        (Nat.le_of_dvd (by decide) (by simpa using h))
      simpa [x.coe_toPNat'] using (hc ⟨x, by omega⟩ x.ne_zero).mp h
    · have hle : (x : ℕ) ≤ 20 := hF x hx
      simpa [x.coe_toPNat'] using (hc ⟨x, by omega⟩ x.ne_zero).mpr (by simpa [x.coe_toPNat'])
  refine ⟨by ext; simp [twentyDivSet_def],
    by simpa using qeq 2 {1, 2, 5, 10} (by decide) (by decide),
    by simpa using qeq 4 {1, 5} (by decide) (by decide),
    by simpa using qeq 5 {1, 2, 4} (by decide) (by decide),
    by simpa using qeq 10 {1, 2} (by decide) (by decide),
    by simpa using qeq 20 {1} (by decide) (by decide), fun a ha ↦ Set.ext fun x ↦ by
      simpa using fun h ↦ ha (mem_twentyDivSet_iff_dvd.mpr (dvd_trans (dvd_mul_right a x) h))⟩
theorem preimageLattice_mulLanguage_twentyDivSet :
    (preimageLattice mulLanguage twentyDivSet : Set (Set ℕ+)) =
      {∅, {1}, {1, 2}, {1, 5}, {1, 2, 4}, {1, 2, 5}, {1, 2, 4, 5},
        {1, 2, 5, 10}, {1, 2, 4, 5, 10}, twentyDivSet, Set.univ} := by
  let 𝔏 := preimageLattice mulLanguage twentyDivSet
  have hq (a : ℕ+) := exactDivSet_mem_preimageLattice (self_mem_preimageLattice _ twentyDivSet) a
  have ⟨_, h2, h4, h5, h10, h20, _⟩ := exactDivSet_twentyDivSet
  have hun (A B C : Set ℕ+) (hAB : A ∪ B = C) (hA : A ∈ 𝔏) (hB : B ∈ 𝔏) : C ∈ 𝔏 :=
    hAB ▸ 𝔏.sup_mem hA hB
  refine Set.Subset.antisymm ?_ (by
    rintro X (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [𝔏.bot_mem, h20 ▸ hq 20, h10 ▸ hq 10, h4 ▸ hq 4, h5 ▸ hq 5,
      hun _ _ _ (by ext; simp; tauto) (h10 ▸ hq 10) (h4 ▸ hq 4),
      hun _ _ _ (by ext; simp; tauto) (h5 ▸ hq 5) (h4 ▸ hq 4), h2 ▸ hq 2,
      hun _ _ _ (by ext; simp; tauto) (h5 ▸ hq 5) (h2 ▸ hq 2),
      self_mem_preimageLattice _ _, 𝔏.top_mem])
  let M : BoundedSublattice (Set ℕ+) :=
    { carrier := { X | X = Set.univ ∨ (X ⊆ twentyDivSet ∧ ∀ x ∈ X, ∀ d : ℕ+, d ∣ x → d ∈ X) }
      supClosed' _ hX _ hY := hX.elim (fun h ↦ Or.inl (by simp [h])) fun ⟨hXs, hXd⟩ ↦
        hY.elim (fun h ↦ Or.inl (by simp [h])) fun ⟨hYs, hYd⟩ ↦ Or.inr ⟨Set.union_subset hXs hYs,
          fun _ hx _ hd ↦ hx.elim (fun h ↦ Or.inl (hXd _ h _ hd)) (Or.inr <| hYd _ · _ hd)⟩
      infClosed' _ hX _ hY := hX.elim (fun h ↦ by simpa [h] using hY) fun ⟨hXs, hXd⟩ ↦
        hY.elim (fun h ↦ by simpa [h] using Or.inr ⟨hXs, hXd⟩) fun ⟨_, hYd⟩ ↦ Or.inr
          ⟨Set.inter_subset_left.trans hXs, fun _ hx _ hd ↦ ⟨hXd _ hx.1 _ hd, hYd _ hx.2 _ hd⟩⟩
      bot_mem' := Or.inr ⟨Set.empty_subset _, fun _ h ↦ h.elim⟩, top_mem' := Or.inl rfl }
  intro X hX; have hsub := preimageLattice_mulLanguage_pnat_le (M := M)
    (Or.inr ⟨Set.Subset.rfl, fun _ hx _ hd ↦
      mem_twentyDivSet_iff_dvd.mpr (dvd_trans hd (mem_twentyDivSet_iff_dvd.mp hx))⟩)
    (fun a Y hY ↦ hY.elim (fun h ↦ Or.inl (by ext; simp [h])) fun ⟨hYs, hYd⟩ ↦
      Or.inr ⟨fun x hx ↦ hYs (hYd (a * x) hx x (dvd_mul_left x a)),
        fun x hx d hd ↦ hYd (a * x) hx (a * d) (mul_dvd_mul_left a hd)⟩) hX
  rcases hsub with rfl | ⟨hXs, hXd⟩; · simp
  classical
  let U : Finset ℕ+ := {1, 2, 4, 5, 10, 20}; let F : Finset ℕ+ := U.filter (· ∈ X)
  have hFmem := (by decide : ∀ G ∈ U.powerset, (∀ x ∈ G, ∀ d ∈ U, (d : ℕ) ∣ (x : ℕ) → d ∈ G) →
      G ∈ ({∅, {1}, {1, 2}, {1, 5}, {1, 2, 4}, {1, 2, 5}, {1, 2, 4, 5}, {1, 2, 5, 10},
        {1, 2, 4, 5, 10}, U} : Finset (Finset ℕ+)))
    F (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) fun x hx d hd hdx ↦
      Finset.mem_filter.mpr ⟨hd, hXd x (Finset.mem_filter.mp hx).2 d (PNat.dvd_iff.mpr hdx)⟩
  have hFX : (F : Set ℕ+) = X := Set.ext fun x ↦ by
    simp only [F, U, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]; rw [twentyDivSet_def] at hXs; exact ⟨(·.2), fun hx ↦ ⟨hXs hx, hx⟩⟩
  rw [← hFX]; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hFmem
  rcases hFmem with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [twentyDivSet_def]
theorem twentyDivMidSet_mem_preimageLattice :
    ({1, 2, 4, 5, 10} : Set ℕ+) ∈ preimageLattice mulLanguage twentyDivSet := by
  rw [← SetLike.mem_coe, preimageLattice_mulLanguage_twentyDivSet]; simp
theorem twentyDivMidSet_notMem_paperList : ({1, 2, 4, 5, 10} : Set ℕ+) ∉
    ({∅, {1}, {1, 2}, {1, 5}, {1, 2, 4}, {1, 2, 5}, {1, 2, 4, 5},
      {1, 2, 5, 10}, twentyDivSet, Set.univ} : Set (Set ℕ+)) := by
  have hm : (10 : ℕ+) ∈ ({1, 2, 4, 5, 10} : Set ℕ+) ∧ (4 : ℕ+) ∈ ({1, 2, 4, 5, 10} : Set ℕ+) ∧
      (20 : ℕ+) ∉ ({1, 2, 4, 5, 10} : Set ℕ+) ∧ (3 : ℕ+) ∉ ({1, 2, 4, 5, 10} : Set ℕ+) := by simp
  rintro (h | h | h | h | h | h | h | h | h | h) <;> (rw [h] at hm; simp [twentyDivSet_def] at hm)
end ConcreteExamples

/-! ### Example `\label{r:morphimes+xbis}`: Valuation congruences, morphisms, and powers of 2 -/
section ValAndPowTwoCongruences
private lemma pval_eq {p n : ℕ} (hp : p.Prime) : padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
private lemma pval_mul {p : ℕ} (hp : p.Prime) (x y : ℕ+) :
    padicValNat p (x * y : ℕ+) = padicValNat p x + padicValNat p y := by
  simp [pval_eq hp, PNat.mul_coe, Nat.factorization_mul x.ne_zero y.ne_zero]
private lemma pval_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : padicValNat p n = 0 := by
  simp [pval_eq hp, Nat.factorization_eq_zero_of_not_dvd h]
private lemma pval_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (k : ℕ) :
    padicValNat r ((p.toPNat' ^ k : ℕ+) : ℕ) = if r = p then k else 0 := by
  rw [pval_eq hr, PNat.pow_coe, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    PNat.toPNat'_coe hp.pos]
  rcases eq_or_ne r p with rfl | hne; · simp [hr.factorization_self]
  · simp [hne, Nat.factorization_eq_zero_of_not_dvd
      (fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd))]
private lemma not_algStable_add_of {c : mulLanguage.Congruence ℕ} {x y z : ℕ}
    (hxy : c x y) (hxz : ¬ c (x + z) (y + z)) :
    c x y ∧ ¬ c (x + z) (y + z) ∧ ¬ IsAlgStable addLanguage (fun a b ↦ c a b) :=
  ⟨hxy, hxz, fun hst ↦ hxz ((isAlgStable_iff.mp hst AddOpFunc.add) (x := ![x, z])
    (y := ![y, z]) fun i ↦ by fin_cases i; exacts [hxy, c.refl z])⟩

/-- Valuation congruence `~_Q` on `ℕ+`. -/
def valSetCong (Q : Set ℕ) : mulLanguage.Congruence ℕ+ :=
  congruenceOfEquivStable (L := mulLanguage)
    (r := fun x y : ℕ+ ↦ ∀ p ∈ Q, p.Prime → padicValNat p x = padicValNat p y)
    ⟨fun _ _ _ _ ↦ rfl, fun h p hpQ hp ↦ (h p hpQ hp).symm,
      fun h₁ h₂ p hpQ hp ↦ (h₁ p hpQ hp).trans (h₂ p hpQ hp)⟩
    (isAlgStable_iff.mpr fun {_} f x y h ↦ by
      cases f; exact fun p hpQ hp ↦ by
        simp only [mulLanguage_funMap_mul, pval_mul hp, h 0 p hpQ hp, h 1 p hpQ hp])
@[simp, grind =] theorem valSetCong_rel (Q : Set ℕ) (x y : ℕ+) :
    valSetCong Q x y ↔ ∀ p ∈ Q, p.Prime → padicValNat p x = padicValNat p y :=
  congruenceOfEquivStable_rel _ _

/-- Valuation congruence `~_Q` on `ℕ`, guarded at `0` so multiplication stays compatible. -/
def valSetCongNat (Q : Set ℕ) : mulLanguage.Congruence ℕ :=
  congruenceOfEquivStable (L := mulLanguage)
    (r := fun x y : ℕ ↦ (x = 0 ↔ y = 0) ∧ ∀ p ∈ Q, p.Prime → padicValNat p x = padicValNat p y)
    ⟨fun _ ↦ ⟨Iff.rfl, fun _ _ _ ↦ rfl⟩,
      fun ⟨h0, hv⟩ ↦ ⟨h0.symm, fun p hpQ hp ↦ (hv p hpQ hp).symm⟩,
      fun ⟨h0₁, hv₁⟩ ⟨h0₂, hv₂⟩ ↦
        ⟨h0₁.trans h0₂, fun p hpQ hp ↦ (hv₁ p hpQ hp).trans (hv₂ p hpQ hp)⟩⟩
    (isAlgStable_iff.mpr fun {_} f x y h ↦ by
      cases f; simp only [mulLanguage_funMap_mul]
      refine ⟨by simp only [mul_eq_zero]; exact or_congr (h 0).1 (h 1).1, fun p hpQ hp ↦ ?_⟩
      by_cases hx0 : x 0 = 0; · simp [hx0, (h 0).1.mp hx0]
      by_cases hx1 : x 1 = 0; · simp [hx1, (h 1).1.mp hx1]
      have hv0 := (h 0).2 p hpQ hp; have hv1 := (h 1).2 p hpQ hp
      simp only [pval_eq hp, Nat.factorization_mul hx0 hx1,
        Nat.factorization_mul (mt (h 0).1.mpr hx0) (mt (h 1).1.mpr hx1), Finsupp.add_apply]
        at hv0 hv1 ⊢; omega)
@[simp, grind =] theorem valSetCongNat_rel (Q : Set ℕ) (x y : ℕ) :
    valSetCongNat Q x y ↔
      (x = 0 ↔ y = 0) ∧ ∀ p ∈ Q, p.Prime → padicValNat p x = padicValNat p y :=
  congruenceOfEquivStable_rel _ _
theorem not_isAlgStable_valSetCong_unguarded :
    ¬ IsAlgStable mulLanguage
      (fun x y : ℕ ↦ ∀ p ∈ ({2} : Set ℕ), padicValNat p x = padicValNat p y) := fun hst ↦ by
  have hm := (isAlgStable_iff.mp hst MulOpFunc.mul) (x := ![0, 2]) (y := ![1, 2]) fun i ↦ by
    fin_cases i
    · exact fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; simp [Nat.padicValNat_def]
    · exact fun _ _ ↦ rfl
  simpa [pval_eq Nat.prime_two, Nat.prime_two.factorization] using hm 2 (Set.mem_singleton 2)
theorem not_isAlgStable_addLanguage_valSetCongNat_two_five :
    valSetCongNat {2, 5} 2 6 ∧ ¬ valSetCongNat {2, 5} (2 + 2) (6 + 2) ∧
      ¬ IsAlgStable addLanguage (fun x y ↦ valSetCongNat {2, 5} x y) :=
  not_algStable_add_of ((valSetCongNat_rel _ _ _).mpr ⟨by omega, fun p hp _ ↦ by
      have hp5 : Nat.Prime 5 := by decide
      rcases hp with rfl | rfl
      · simp [pval_eq Nat.prime_two, show (6 : ℕ) = 2 * 3 from rfl, Nat.prime_two.factorization,
          Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0),
          (by decide : Nat.Prime 3).factorization]
      · simp [pval_not_dvd hp5 (by decide : ¬ 5 ∣ 2), pval_not_dvd hp5 (by decide : ¬ 5 ∣ 6)]⟩)
    fun h ↦ by
      have h2 := ((valSetCongNat_rel _ _ _).mp h).2 2 (Or.inl rfl) Nat.prime_two
      simp only [pval_eq Nat.prime_two, show (2 + 2 : ℕ) = 2 ^ 2 from rfl,
        show (6 + 2 : ℕ) = 2 ^ 3 from rfl, Nat.prime_two.factorization_pow,
        Finsupp.single_eq_same] at h2; omega
theorem not_isAlgStable_addLanguage_valSetCongNat {Q : Set ℕ}
    (hQ1 : ∃ p ∈ Q, p.Prime) (hQ2 : ∃ q : ℕ, q.Prime ∧ q ∉ Q) :
    ¬ IsAlgStable addLanguage (fun x y ↦ valSetCongNat Q x y) := by
  obtain ⟨p, hpQ, hp⟩ := hQ1; obtain ⟨q, hq, hqQ⟩ := hQ2
  let k := padicValNat p (q - 1) + 1; let z := p ^ k - 1
  have hpk : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  refine (not_algStable_add_of (x := 1) (y := q) (z := z)
    ((valSetCongNat_rel _ _ _).mpr ⟨by simp [hq.ne_zero], fun r hrQ hr ↦ by
      rw [pval_not_dvd hr hr.not_dvd_one,
        pval_not_dvd hr fun hd ↦ hqQ ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd ▸ hrQ)]⟩)
    fun h ↦ ?_).2.2
  have hv := ((valSetCongNat_rel _ _ _).mp h).2 p hpQ hp
  rw [show 1 + z = p ^ k by omega, show q + z = p ^ k + (q - 1) by have := hq.two_le; omega,
    pval_eq hp, pval_eq hp, hp.factorization_pow, Finsupp.single_eq_same] at hv
  have hle_k := (hp.pow_dvd_iff_le_factorization (by have := hq.two_le; omega)).mp
    ((Nat.dvd_add_right dvd_rfl).mp ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hv.le))
  rw [← pval_eq hp] at hle_k; omega

/-- The `Q`-prime part $\varphi_Q(x) = \prod_{p \in Q} p^{v_p(x)}$ on `ℕ+` and `ℕ`. -/
def primePartMap (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x : ℕ+) : ℕ+ :=
  ⟨∏ p ∈ (x : ℕ).primeFactors.filter (· ∈ Q), p ^ padicValNat p x,
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hp ↦
      pow_ne_zero _ (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne')⟩
theorem primePartMap_def (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x : ℕ+) :
    (primePartMap Q x : ℕ) = ∏ p ∈ (x : ℕ).primeFactors.filter (· ∈ Q), p ^ padicValNat p x := by
  rfl
@[simp, grind =] theorem primePartMap_coe (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x : ℕ+) :
    (primePartMap Q x : ℕ) = ∏ p ∈ (x : ℕ).primeFactors.filter (· ∈ Q), p ^ padicValNat p x := by
  rfl
theorem primePartMap_mul (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x y : ℕ+) :
    primePartMap Q (x * y) = primePartMap Q x * primePartMap Q y := PNat.eq <| by
  let S := (x : ℕ).primeFactors ∪ (y : ℕ).primeFactors
  have hSp : ∀ p ∈ S, p.Prime := fun _ hp ↦
    (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hsub (z : ℕ+) (hS : (z : ℕ).primeFactors ⊆ S) :
      (primePartMap Q z : ℕ) = ∏ p ∈ S.filter (· ∈ Q), p ^ padicValNat p z :=
    primePartMap_coe Q z ▸ Finset.prod_subset (Finset.filter_subset_filter _ hS) fun p hpS hpz ↦
      by simp [pval_not_dvd (hSp p (Finset.mem_filter.mp hpS).1) fun hd ↦ hpz
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hSp p (Finset.mem_filter.mp hpS).1, hd,
          z.ne_zero⟩, (Finset.mem_filter.mp hpS).2⟩)]
  rw [PNat.mul_coe, hsub (x * y) (by rw [PNat.mul_coe, Nat.primeFactors_mul x.ne_zero y.ne_zero]),
    hsub x Finset.subset_union_left, hsub y Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [pval_mul (hSp p (Finset.mem_filter.mp hp).1), pow_add]
theorem primePartMap_prime_mem {Q : Set ℕ} [DecidablePred (· ∈ Q)] {p : ℕ}
    (hp : p.Prime) (hpQ : p ∈ Q) : primePartMap Q p.toPNat' = p.toPNat' := PNat.eq <| by
  have hflt : ({p} : Finset ℕ).filter (· ∈ Q) = {p} :=
    Finset.filter_true_of_mem fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hpQ
  simp [PNat.toPNat'_coe hp.pos, hp.primeFactors, hflt, pval_eq hp, hp.factorization_self]
theorem primePartMap_prime_notMem {Q : Set ℕ} [DecidablePred (· ∈ Q)] {p : ℕ}
    (hp : p.Prime) (hpQ : p ∉ Q) : primePartMap Q p.toPNat' = 1 :=
  PNat.eq (by simp [PNat.toPNat'_coe hp.pos, hp.primeFactors, hpQ])
/-- `mulLanguage`-endomorphism `φ_Q` on `ℕ+`. -/
def primePartHom (Q : Set ℕ) [DecidablePred (· ∈ Q)] : ℕ+ →[mulLanguage] ℕ+ :=
  ⟨primePartMap Q, fun f _ ↦ by cases f; simp [primePartMap_mul], fun r ↦ r.elim⟩
@[simp] theorem coe_primePartHom (Q : Set ℕ) [DecidablePred (· ∈ Q)] :
    ⇑(primePartHom Q) = primePartMap Q := by rfl

/-- The `Q`-prime part $\varphi_Q(x)$ on `ℕ`, sending `0 ↦ 0`. -/
def primePartNatMap (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x : ℕ) : ℕ :=
  if x = 0 then 0 else (primePartMap Q x.toPNat' : ℕ)
theorem primePartNatMap_def (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x : ℕ) :
    primePartNatMap Q x = if x = 0 then 0 else (primePartMap Q x.toPNat' : ℕ) := by rfl
@[simp] theorem primePartNatMap_coe (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x : ℕ+) :
    primePartNatMap Q (x : ℕ) = (primePartMap Q x : ℕ) := by
  simp [primePartNatMap_def, x.ne_zero, x.coe_toPNat']
theorem primePartNatMap_mul (Q : Set ℕ) [DecidablePred (· ∈ Q)] (x y : ℕ) :
    primePartNatMap Q (x * y) = primePartNatMap Q x * primePartNatMap Q y := by
  by_cases hx : x = 0; · simp [primePartNatMap_def, hx]
  by_cases hy : y = 0; · simp [primePartNatMap_def, hy]
  let x' : ℕ+ := ⟨x, Nat.pos_of_ne_zero hx⟩; let y' : ℕ+ := ⟨y, Nat.pos_of_ne_zero hy⟩
  have h := congrArg PNat.val (primePartMap_mul Q x' y')
  rwa [PNat.mul_coe, ← primePartNatMap_coe Q x', ← primePartNatMap_coe Q y',
    ← primePartNatMap_coe Q (x' * y'), PNat.mul_coe] at h

/-- `mulLanguage`-endomorphism `φ_Q` on `ℕ`. -/
def primePartNatHom (Q : Set ℕ) [DecidablePred (· ∈ Q)] : ℕ →[mulLanguage] ℕ :=
  ⟨primePartNatMap Q, fun f _ ↦ by cases f; simp [primePartNatMap_mul], fun r ↦ r.elim⟩
@[simp] theorem coe_primePartNatHom (Q : Set ℕ) [DecidablePred (· ∈ Q)] :
    ⇑(primePartNatHom Q) = primePartNatMap Q := by rfl

private noncomputable def nthP (n : ℕ) : ℕ :=
  (Set.Infinite.natEmbedding _ Nat.infinite_setOfPred_prime n).1
private lemma nthP_prime (k : ℕ) : (nthP k).Prime :=
  (Set.Infinite.natEmbedding _ Nat.infinite_setOfPred_prime k).2
private lemma nthP_inj {m n : ℕ} (h : nthP m = nthP n) : m = n :=
  (Set.Infinite.natEmbedding _ Nat.infinite_setOfPred_prime).injective (Subtype.ext h)
private lemma uncountable_of {α : Type*} (f : Set ℕ → α) (hf : Function.Injective f) :
    ¬ Countable α := fun _ ↦
  let ⟨g, hg⟩ := @exists_injective_nat (Set ℕ) hf.countable; Function.cantor_injective g hg
private lemma valSetCong_nthP (S : Set ℕ) (n : ℕ) :
    n ∈ S ↔ ¬ valSetCong (nthP '' S) (nthP n).toPNat' 1 := by
  have hnp := nthP_prime n; rw [valSetCong_rel]
  refine ⟨fun hn hv ↦ ?_, fun hnot ↦ by_contra fun hn ↦ hnot ?_⟩
  · have h := hv (nthP n) ⟨n, hn, rfl⟩ hnp
    simp [PNat.toPNat'_coe hnp.pos, pval_eq hnp, hnp.factorization_self] at h
  · rintro q ⟨m, hmS, rfl⟩ hq
    rw [PNat.val_ofNat, PNat.toPNat'_coe hnp.pos, pval_not_dvd hq hq.not_dvd_one,
      pval_not_dvd hq fun hd ↦ hn (nthP_inj ((Nat.prime_dvd_prime_iff_eq hq hnp).mp hd) ▸ hmS)]
private lemma primePartMap_nthP (S : Set ℕ) [DecidablePred (· ∈ nthP '' S)] (n : ℕ) :
    n ∈ S ↔ primePartMap (nthP '' S) (nthP n).toPNat' = (nthP n).toPNat' :=
  have hnp := nthP_prime n
  ⟨fun hn ↦ primePartMap_prime_mem hnp ⟨n, hn, rfl⟩, fun heq ↦ by_contra fun hn ↦ by
    have h0 := primePartMap_prime_notMem (Q := nthP '' S) hnp
      fun ⟨_, hm', e⟩ ↦ hn (nthP_inj e ▸ hm')
    rw [heq] at h0
    have h1 := congrArg PNat.val h0
    rw [PNat.toPNat'_coe hnp.pos] at h1; have := hnp.one_lt; change nthP n = 1 at h1; omega⟩

/-- Uncountability of `mulLanguage`-congruences and endomorphisms vs. countability for
`addLanguage`. -/
theorem uncountable_mulLanguage_congruence_pnat : ¬ Countable (mulLanguage.Congruence ℕ+) :=
  uncountable_of (fun S : Set ℕ ↦ valSetCong (nthP '' S)) fun _ _ h ↦ Set.ext fun n ↦ by
    dsimp only at h; rw [valSetCong_nthP _ n, valSetCong_nthP _ n, h]
theorem uncountable_mulLanguage_congruence_nat : ¬ Countable (mulLanguage.Congruence ℕ) :=
  uncountable_of (fun S : Set ℕ ↦ valSetCongNat (nthP '' S)) fun _ _ h ↦ Set.ext fun n ↦ by
    have hi (S : Set ℕ) : n ∈ S ↔ ¬ valSetCongNat (nthP '' S) (nthP n) 1 := by
      have hnp := nthP_prime n; simp [valSetCong_nthP S n, PNat.toPNat'_coe hnp.pos, hnp.ne_zero]
    dsimp only at h; rw [hi _, hi _, h]
theorem uncountable_mulLanguage_hom_pnat : ¬ Countable (ℕ+ →[mulLanguage] ℕ+) := by
  classical
  exact uncountable_of (fun S : Set ℕ ↦ primePartHom (nthP '' S)) fun _ _ h ↦
    Set.ext fun n ↦ by
      dsimp only at h; rw [primePartMap_nthP _ n, primePartMap_nthP _ n,
        ← coe_primePartHom (nthP '' _), h, coe_primePartHom]
theorem uncountable_mulLanguage_hom_nat : ¬ Countable (ℕ →[mulLanguage] ℕ) := by
  classical
  exact uncountable_of (fun S : Set ℕ ↦ primePartNatHom (nthP '' S)) fun _ _ h ↦
    Set.ext fun n ↦ by
      have hp (S : Set ℕ) : n ∈ S ↔ primePartNatHom (nthP '' S) (nthP n) = nthP n := by
        have hnp := nthP_prime n; rw [coe_primePartNatHom, ← PNat.toPNat'_coe hnp.pos,
          primePartNatMap_coe, PNat.coe_inj, primePartMap_nthP S n]
      dsimp only at h; rw [hp _, hp _, h]
theorem countable_addLanguage_congruence_nat : Countable (addLanguage.Congruence ℕ) :=
  Function.Surjective.countable
    (f := fun | (none : Option (ℕ × ℕ+)) => ⊥ | some ⟨a, k⟩ => fryingPanCongAdd a k) fun c ↦
      (addLanguage_congruence_eq_bot_or_fryingPan c).elim (⟨none, ·.symm⟩)
        fun ⟨a, k, h⟩ ↦ ⟨some ⟨a, k⟩, h.symm⟩
theorem countable_addLanguage_hom_nat : Countable (ℕ →[addLanguage] ℕ) :=
  Function.Injective.countable (f := fun φ : ℕ →[addLanguage] ℕ ↦ φ 1) fun φ₁ φ₂ h1 ↦ by
    have heval (φ : ℕ →[addLanguage] ℕ) (n : ℕ) : φ n = n * φ 1 := Nat.rec
      (by simpa using (φ.map_fun AddOpFunc.add ![0, 0]).symm) (fun n ih ↦ by
        have hm : φ (n + 1) = φ n + φ 1 := by simpa using φ.map_fun AddOpFunc.add ![n, 1]
        rw [hm, ih, Nat.succ_mul]) n
    ext n; dsimp only at h1; rw [heval φ₁ n, heval φ₂ n, h1]

/-- Literal relation of `\label{r:morphimes+xbis}` (`x = y` or both powers of `2`). -/
def powTwoRel (x y : ℕ) : Prop := x = y ∨ ((∃ m : ℕ, x = 2 ^ m) ∧ (∃ n : ℕ, y = 2 ^ n))
theorem powTwoRel_def (x y : ℕ) :
    powTwoRel x y = (x = y ∨ ((∃ m : ℕ, x = 2 ^ m) ∧ (∃ n : ℕ, y = 2 ^ n))) := by rfl
@[simp, grind =] theorem powTwoRel_iff {x y : ℕ} :
    powTwoRel x y ↔ x = y ∨ ((∃ m : ℕ, x = 2 ^ m) ∧ (∃ n : ℕ, y = 2 ^ n)) := Iff.rfl
theorem equivalence_powTwoRel : Equivalence powTwoRel where
  refl _ := Or.inl rfl
  symm := by rintro x y (rfl | ⟨hx, hy⟩); exacts [Or.inl rfl, Or.inr ⟨hy, hx⟩]
  trans := by rintro x y z (rfl | ⟨hx, _⟩) (rfl | ⟨_, hz⟩)
              exacts [Or.inl rfl, Or.inr ⟨‹_›, hz⟩, Or.inr ⟨hx, ‹_›⟩, Or.inr ⟨hx, hz⟩]
private lemma six_not_pow2 : ¬ ∃ n : ℕ, 6 = 2 ^ n := fun ⟨_, hn⟩ ↦ by
  have := (by decide : Nat.Prime 3).dvd_of_dvd_pow ⟨2, hn.symm⟩; omega
theorem not_isAlgStable_mulLanguage_powTwoRel :
    powTwoRel 2 4 ∧ powTwoRel 3 3 ∧ ¬ powTwoRel (2 * 3) (4 * 3) ∧
      ¬ IsAlgStable mulLanguage powTwoRel :=
  have h612 : ¬ powTwoRel (2 * 3) (4 * 3) := fun h ↦ h.elim (fun _ ↦ by omega) (six_not_pow2 ·.1)
  ⟨Or.inr ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩, Or.inl rfl, h612, fun hst ↦ h612 <| by
    have hm := (isAlgStable_iff.mp hst MulOpFunc.mul) (x := ![2, 3]) (y := ![4, 3]) fun i ↦ by
      fin_cases i; exacts [Or.inr ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩, Or.inl rfl]
    simpa using hm⟩

/-- Characteristic indicator `ℕ → ZMod 2` of powers of `2`. -/
noncomputable def isPowTwoZMod2 (x : ℕ) : ZMod 2 :=
  by classical exact if ∃ n : ℕ, x = 2 ^ n then 1 else 0
theorem isPowTwoZMod2_def (x : ℕ) :
    isPowTwoZMod2 x = (by classical exact if ∃ n : ℕ, x = 2 ^ n then 1 else 0) := by rfl
@[simp, grind =] theorem isPowTwoZMod2_apply (x : ℕ) :
    isPowTwoZMod2 x =
      by classical exact if ∃ n : ℕ, x = 2 ^ n then (1 : ZMod 2) else 0 := by rfl
theorem isPowTwoZMod2_mul (x y : ℕ) :
    isPowTwoZMod2 (x * y) = isPowTwoZMod2 x * isPowTwoZMod2 y := by
  classical
  have hiff : (∃ k : ℕ, x * y = 2 ^ k) ↔ (∃ m : ℕ, x = 2 ^ m) ∧ (∃ n : ℕ, y = 2 ^ n) :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨(Nat.dvd_prime_pow Nat.prime_two).mp ⟨y, hk.symm⟩ |>.imp fun _ h ↦ h.2,
        (Nat.dvd_prime_pow Nat.prime_two).mp ⟨x, by rw [mul_comm, ← hk]⟩ |>.imp fun _ h ↦ h.2⟩,
      fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨m + n, hm ▸ hn ▸ (pow_add 2 m n).symm⟩⟩
  simp only [isPowTwoZMod2_apply, hiff]
  by_cases hx : ∃ m : ℕ, x = 2 ^ m <;> by_cases hy : ∃ n : ℕ, y = 2 ^ n <;> simp [hx, hy]
/-- `mulLanguage`-homomorphism `ℕ → ZMod 2` from the powers-of-`2` indicator. -/
noncomputable def isPowTwoZMod2Hom : ℕ →[mulLanguage] ZMod 2 :=
  ⟨isPowTwoZMod2, fun f _ ↦ by cases f; exact isPowTwoZMod2_mul _ _, fun r ↦ r.elim⟩
@[simp] theorem coe_isPowTwoZMod2Hom : ⇑isPowTwoZMod2Hom = isPowTwoZMod2 := by rfl

/-- `MonoidWithZeroHom` `ℕ →*₀ ZMod 2` from the powers-of-`2` indicator. -/
noncomputable def isPowTwoZMod2MonoidWithZeroHom : ℕ →*₀ ZMod 2 where
  toFun := isPowTwoZMod2
  map_zero' := by classical rw [isPowTwoZMod2_apply, ite_eq_right_iff]
                            exact fun ⟨n, hn⟩ ↦ absurd hn.symm (pow_ne_zero n two_ne_zero)
  map_one' := by classical
    rw [isPowTwoZMod2_apply, ite_eq_left_iff]; exact fun h ↦ absurd ⟨0, rfl⟩ h
  map_mul' := isPowTwoZMod2_mul
@[simp] theorem coe_isPowTwoZMod2MonoidWithZeroHom :
    ⇑isPowTwoZMod2MonoidWithZeroHom = isPowTwoZMod2 := by rfl
theorem not_exists_addLanguage_hom_isPowTwoZMod2 :
    ¬ ∃ ψ : ℕ →[addLanguage] ZMod 2, ⇑ψ = ⇑isPowTwoZMod2Hom := by
  classical rintro ⟨ψ, hψ⟩; have hadd := ψ.map_fun AddOpFunc.add ![6, 1]
  have h7 : ¬ ∃ n : ℕ, 6 + 1 = 2 ^ n := fun ⟨n, hn⟩ ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn0; · omega
    have := dvd_pow_self 2 hn0.ne'; omega
  simp [addLanguage_funMap_add, hψ, h7, six_not_pow2,
    (⟨0, rfl⟩ : ∃ n : ℕ, (1 : ℕ) = 2 ^ n)] at hadd

/-- Two-class powers-of-`2` congruence (`Congruence.ker isPowTwoZMod2Hom`). -/
noncomputable def powTwoIndicatorCong : mulLanguage.Congruence ℕ :=
  Congruence.ker isPowTwoZMod2Hom
@[simp, grind =] theorem powTwoIndicatorCong_rel (x y : ℕ) :
    powTwoIndicatorCong x y ↔ ((∃ m : ℕ, x = 2 ^ m) ↔ (∃ n : ℕ, y = 2 ^ n)) := by
  classical simp only [powTwoIndicatorCong, Congruence.ker_rel, coe_isPowTwoZMod2Hom,
    isPowTwoZMod2_apply]
  by_cases hx : ∃ m : ℕ, x = 2 ^ m <;> by_cases hy : ∃ n : ℕ, y = 2 ^ n <;> simp [hx, hy]
theorem not_isAlgStable_addLanguage_powTwoIndicatorCong :
    powTwoIndicatorCong 2 4 ∧ ¬ powTwoIndicatorCong (2 + 4) (4 + 4) ∧
      ¬ IsAlgStable addLanguage (fun x y ↦ powTwoIndicatorCong x y) :=
  not_algStable_add_of ((powTwoIndicatorCong_rel 2 4).mpr ⟨fun _ ↦ ⟨2, rfl⟩, fun _ ↦ ⟨1, rfl⟩⟩)
    fun h ↦ six_not_pow2 ((powTwoIndicatorCong_rel 6 8).mp h |>.mpr ⟨3, rfl⟩)

/-- Odd-part congruence on `ℕ`, equal to `Congruence.conGen powTwoRel`. -/
def oddPartCongNat : mulLanguage.Congruence ℕ := valSetCongNat { p : ℕ | p.Prime ∧ p ≠ 2 }
theorem oddPartCongNat_eq_conGen_powTwoRel : oddPartCongNat = Congruence.conGen powTwoRel := by
  let G := Congruence.conGen (L := mulLanguage) powTwoRel
  refine le_antisymm (fun x y hxy ↦ ?_) (Congruence.conGen_le_iff.mpr ?_)
  · rw [oddPartCongNat, valSetCongNat_rel] at hxy
    by_cases hx0 : x = 0; · rw [hx0, hxy.1.mp hx0]; exact G.refl 0
    have hxy' : ordCompl[2] x = ordCompl[2] y := Nat.eq_of_factorization_eq
      (Nat.ordCompl_pos 2 hx0).ne' (Nat.ordCompl_pos 2 (mt hxy.1.mpr hx0)).ne' fun p ↦ by
        by_cases hp : p.Prime
        · by_cases hp2 : p = 2; · subst hp2; simp [Nat.factorization_ordCompl]
          · simp [Nat.factorization_ordCompl, Finsupp.erase_ne hp2, ← pval_eq hp,
              hxy.2 p ⟨hp, hp2⟩ hp]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    rw [← Nat.ordProj_mul_ordCompl_eq_self x 2, ← Nat.ordProj_mul_ordCompl_eq_self y 2, ← hxy']
    exact G.fun_equiv MulOpFunc.mul (x := ![2 ^ x.factorization 2, ordCompl[2] x])
      (y := ![2 ^ y.factorization 2, ordCompl[2] x]) fun i ↦ by
        fin_cases i; exacts [Congruence.le_conGen_of_rel (Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩), G.refl _]
  · rintro x y (rfl | ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩); · exact oddPartCongNat.refl x
    exact (valSetCongNat_rel _ _ _).mpr ⟨by simp, fun p ⟨_, hp2⟩ hp ↦ by
      simp [pval_eq hp, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2]⟩
theorem not_isAlgStable_addLanguage_oddPartCongNat :
    oddPartCongNat 2 4 ∧ ¬ oddPartCongNat (2 + 4) (4 + 4) ∧
      ¬ IsAlgStable addLanguage (fun x y ↦ oddPartCongNat x y) :=
  not_algStable_add_of (oddPartCongNat_eq_conGen_powTwoRel ▸
      Congruence.le_conGen_of_rel (Or.inr ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩)) fun h ↦ by
    have hp3 : Nat.Prime 3 := by decide
    have h3 := ((valSetCongNat_rel _ _ _).mp h).2 3 ⟨hp3, by decide⟩ hp3
    simp only [pval_eq hp3, show (2 + 4 : ℕ) = 2 * 3 from rfl, show (4 + 4 : ℕ) = 2 ^ 3 from rfl,
      Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
      hp3.factorization_self] at h3
    have h23 : Nat.factorization 2 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)
    omega
end ValAndPowTwoCongruences

/-! ### Theorem `\label{thm:iplX}`: Multiplicative characterization on `ℕ+` -/
section TheoremIplX
/-- Every finite subset of `ℕ+` is `mulLanguage`-recognizable. -/
theorem isRecognizable_mulLanguage_pnat_of_finite {L : Set ℕ+} (hL : L.Finite) :
    IsRecognizable mulLanguage L := by
  classical let M : ℕ := hL.toFinset.sup fun x : ℕ+ ↦ (x : ℕ)
  have hle : ∀ y ∈ L, (y : ℕ) ≤ M := fun y hy ↦ Finset.le_sup (hL.mem_toFinset.mpr hy)
  let φ : ℕ+ →[mulLanguage] FryingPan (M + 1) 1 := ⟨fun x ↦ fryingPanMap (M + 1) 1 (x : ℕ),
    fun f _ ↦ by cases f; simp [PNat.mul_coe, fryingPanMap_mul], fun r ↦ r.elim⟩
  refine isRecognizable_of_hom φ (T := { z | ∃ x ∈ L, z.val.1 = (x : ℕ) }) (Set.ext fun x ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, DFunLike.coe, φ, fryingPanMap_val,
    fryingPanClamp_def]
  refine ⟨fun hx ↦ ⟨x, hx, ite_eq_left_iff.mpr fun _ ↦ absurd (hle x hx) (by omega)⟩,
    fun ⟨y, hy, hc⟩ ↦ ?_⟩
  split_ifs at hc; · exact PNat.eq hc ▸ hy
  · have := hle y hy; simp only [PNat.val_ofNat, Nat.mod_one, add_zero] at hc; omega
private lemma exists_pow_of_mul_closed {f : ℕ+ → ℕ+}
    (hlat : ∀ L : Set ℕ+, L.Finite → f ⁻¹' L ∈ preimageLattice mulLanguage L) (b q : ℕ+) :
    ∃ n : ℕ, f (b * q) = f b * q ^ n := by
  let L : Set ℕ+ := { y : ℕ+ | ∃ j : ℕ, y * q ^ j = f (b * q) }
  have hLfin : L.Finite := ((Set.finite_le_nat (f (b * q) : ℕ)).preimage
    PNat.coe_injective.injOn).subset fun y ⟨j, hj⟩ ↦ by
      simpa [← hj] using Nat.le_mul_of_pos_right (y : ℕ) (pow_pos q.pos j)
  obtain ⟨F, hF⟩ := mem_preimageLattice_mulLanguage_pnat_iff.mp (hlat L hLfin)
  have ha : b * q ∈ ⋃ Γ ∈ F, ⋂ c ∈ Γ, exactDivSet L c := hF ▸ ⟨0, by simp⟩
  simp only [Set.mem_iUnion, Set.mem_iInter, mem_exactDivSet] at ha; rcases ha with ⟨Γ, hΓF, hΓ⟩
  have hb : b ∈ f ⁻¹' L := hF.symm ▸ Set.mem_iUnion₂.mpr ⟨Γ, hΓF, Set.mem_iInter₂.mpr fun c hc ↦
    let ⟨j, hj⟩ := hΓ c hc; mem_exactDivSet.mpr ⟨j + 1, by
      rw [show (c * b) * q ^ (j + 1) = (c * (b * q)) * q ^ j by ring, hj]⟩⟩
  exact ⟨hb.choose, hb.choose_spec.symm⟩
private lemma exists_exp_of_closed_preimageLattice {f : ℕ+ → ℕ+}
    (hlat : ∀ L : Set ℕ+, L.Finite → f ⁻¹' L ∈ preimageLattice mulLanguage L) :
    ∃ n : ℕ, ∀ x : ℕ+, f x = f 1 * x ^ n := by
  classical choose exp hexp using fun x : ℕ+ ↦ by simpa using exists_pow_of_mul_closed hlat 1 x
  have hside (u v : ℕ+) (hu : 1 < u) (huv : Nat.Coprime (u : ℕ) (v : ℕ)) :
      exp (u * v) = exp u := by
    obtain ⟨m, hm⟩ := exists_pow_of_mul_closed hlat u v
    have hc : u ^ exp (u * v) * v ^ exp (u * v) = u ^ exp u * v ^ m := by
      rw [← mul_pow]; exact mul_left_cancel (a := f 1) (by rw [← hexp _, hm, hexp u, mul_assoc])
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (show (u : ℕ) ≠ 1 from Nat.ne_of_gt hu)
    have hf := congrArg (fun z : ℕ+ ↦ (z : ℕ).factorization p) hc
    simp only [PNat.mul_coe, PNat.pow_coe, Nat.factorization_mul (pow_ne_zero _ u.ne_zero)
      (pow_ne_zero _ v.ne_zero), Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd fun h ↦ hp.not_dvd_one
        (huv ▸ Nat.dvd_gcd hpa h), mul_zero, add_zero] at hf
    exact Nat.eq_of_mul_eq_mul_right (hp.factorization_pos_of_dvd u.ne_zero hpa) hf
  refine ⟨exp 2, fun x ↦ ?_⟩; rcases eq_or_ne x 1 with rfl | hx1; · simp
  let z : ℕ+ := x * 2 + 1
  have hz (w : ℕ+) (hw1 : 1 < w) (hw : (w : ℕ) ∣ (x * 2 : ℕ+)) : exp w = exp z :=
    have hcop : Nat.Coprime (w : ℕ) (z : ℕ) := Nat.coprime_of_dvd fun p hp hpw hpz ↦
      hp.not_dvd_one ((Nat.dvd_add_right (dvd_trans hpw hw)).mp hpz)
    (hside w z hw1 hcop).symm.trans (mul_comm w z ▸ hside z w (PNat.lt_add_left 1 _) hcop.symm)
  rw [← (hz x (lt_of_le_of_ne x.pos hx1.symm) (dvd_mul_right _ _)).trans
    (hz 2 (by decide) (dvd_mul_left _ _)).symm, hexp x]

/-- Every `x ↦ c * x ^ n` on `ℕ+` preserves every `mulLanguage`-stable preorder (`(ii) → (i)`). -/
theorem isUnaryStablePreorderPreserving_mulLanguage_const_mul_pow (c : ℕ+) (n : ℕ) :
    IsUnaryStablePreorderPreserving mulLanguage (fun x : ℕ+ ↦ c * x ^ n) := by
  rw [isUnaryStablePreorderPreserving_iff]; intro r hr x y hxy
  rcases isStablePreorder_iff.mp hr with ⟨hrefl, _, hst⟩
  have hpow : ∀ k : ℕ, r (x ^ k) (y ^ k) := Nat.rec (by simpa using hrefl 1) fun k ih ↦ by
    rw [pow_succ, pow_succ]; exact (isAlgStable_iff.mp hst MulOpFunc.mul) (x := ![x ^ k, x])
      (y := ![y ^ k, y]) fun i ↦ by fin_cases i; exacts [ih, hxy]
  exact (isAlgStable_iff.mp hst MulOpFunc.mul) (x := ![c, x ^ n]) (y := ![c, y ^ n])
    fun i ↦ by fin_cases i; exacts [hrefl c, hpow n]
theorem isClosedPreimage_preimageLattice_mulLanguage_const_mul_pow (c : ℕ+) (n : ℕ)
    {L : Set ℕ+} (hrec : IsRecognizable mulLanguage L) :
    IsClosedPreimage (fun x : ℕ+ ↦ c * x ^ n) (preimageLattice mulLanguage L : Set (Set ℕ+)) :=
  ((preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage
    mulLanguage (fun x : ℕ+ ↦ c * x ^ n)).mp
      (isUnaryStablePreorderPreserving_mulLanguage_const_mul_pow c
        n).preserves_finiteIndex_stablePreorder) L hrec
private lemma exists_exp_of_isUnaryCongPreserving_mulLanguage {f : ℕ+ → ℕ+}
    (hcp : IsUnaryCongPreserving mulLanguage f) : ∃ n : ℕ, ∀ x : ℕ+, f x = f 1 * x ^ n := by
  rw [isUnaryCongPreserving_iff] at hcp
  let θ (p k : ℕ) : ℕ := if hp : p.Prime then padicValNat p (f (p.toPNat' ^ k)) else 0
  have hθ {p : ℕ} (hp : p.Prime) (x : ℕ+) : padicValNat p (f x) = θ p (padicValNat p x) := by
    have hrel : valSetCong {p} x (p.toPNat' ^ padicValNat p x) := (valSetCong_rel _ _ _).mpr
      fun r hr _ ↦ by rw [Set.mem_singleton_iff.mp hr, pval_prime_pow hp hp]; simp
    simpa [θ, hp] using (valSetCong_rel {p} (f x) _).mp
      (hcp (valSetCong {p}) hrel) p (Set.mem_singleton p) hp
  let sumCong {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : mulLanguage.Congruence ℕ+ :=
    congruenceOfEquivStable (L := mulLanguage) (r := fun x y : ℕ+ ↦
      padicValNat p x + padicValNat q x = padicValNat p y + padicValNat q y)
      ⟨fun _ ↦ rfl, (·.symm), (·.trans ·)⟩ (isAlgStable_iff.mpr fun {_} g _ _ h ↦ by
        cases g; simp only [mulLanguage_funMap_mul, pval_mul hp, pval_mul hq]
        have h0 := h 0; have h1 := h 1; omega)
  have hstep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
      θ p (k + 1) + θ q 0 = θ p k + θ q 1 := by
    have hq1 (r : ℕ) (hr : r.Prime) : padicValNat r (p.toPNat' ^ k * q.toPNat' : ℕ+) =
        (if r = p then k else 0) + (if r = q then 1 else 0) := by
      rw [pval_mul hr, pval_prime_pow hp hr k, ← pow_one q.toPNat', pval_prime_pow hq hr 1]
    have hrel : sumCong hp hq (p.toPNat' ^ (k + 1)) (p.toPNat' ^ k * q.toPNat') :=
      (congruenceOfEquivStable_rel _ _).mpr <| by
        rw [pval_prime_pow hp hp, pval_prime_pow hp hq, hq1 p hp, hq1 q hq]; simp [hpq, hpq.symm]
    have hres := (congruenceOfEquivStable_rel _ _).mp (hcp (sumCong hp hq) hrel)
    rw [hθ hp, hθ hq, hθ hp, hθ hq, pval_prime_pow hp hp, pval_prime_pow hp hq,
      hq1 p hp, hq1 q hq] at hres; simpa [hpq, hpq.symm] using hres
  obtain ⟨q₀, hq₀_le, hq₀⟩ := Nat.exists_infinite_primes ((f 1 : ℕ) + 2)
  obtain ⟨q₁, hq₁_le, hq₁⟩ := Nat.exists_infinite_primes (q₀ + 1)
  have hz {q : ℕ} (hq : q.Prime) (hle : (f 1 : ℕ) + 2 ≤ q) : θ q 0 = 0 := by
    simp [θ, hq, pval_not_dvd hq fun hd ↦ by have := Nat.le_of_dvd (f 1).pos hd; omega]
  have hz0 := hz hq₀ hq₀_le; have hz1 := hz hq₁ (by omega)
  have hn1 : θ q₁ 1 = θ q₀ 1 := by simpa [hz0, hz1] using (hstep hq₀ hq₁ (by omega) 0).symm
  have hform {p : ℕ} (hp : p.Prime) (k : ℕ) : θ p k = θ p 0 + k * θ q₀ 1 := Nat.rec (by simp)
    (fun k ih ↦ by
      have hs : θ p (k + 1) = θ p k + θ q₀ 1 := by
        by_cases hp0 : p = q₀
        · subst hp0; simpa [hz1, hn1] using hstep hq₀ hq₁ (by omega) k
        · simpa [hz0] using hstep hp hq₀ hp0 k
      rw [hs, ih, Nat.succ_mul]; ring) k
  refine ⟨θ q₀ 1, fun x ↦ PNat.eq (Nat.eq_of_factorization_eq (f x).ne_zero
    (f 1 * x ^ θ q₀ 1).ne_zero fun p ↦ ?_)⟩
  by_cases hp : p.Prime
  · rw [PNat.mul_coe, PNat.pow_coe,
      Nat.factorization_mul (f 1).ne_zero (pow_ne_zero _ x.ne_zero), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← pval_eq hp, ← pval_eq hp,
      ← pval_eq hp, hθ hp x, hform hp (padicValNat p x), hθ hp 1]; simp [pval_eq hp, mul_comm]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Characterization of `IsUnaryCongPreserving mulLanguage f` for all `f : ℕ+ → ℕ+`. -/
theorem isUnaryCongPreserving_mulLanguage_pnat_iff (f : ℕ+ → ℕ+) :
    IsUnaryCongPreserving mulLanguage f ↔ ∃ n : ℕ, ∀ x : ℕ+, f x = f 1 * x ^ n :=
  ⟨exists_exp_of_isUnaryCongPreserving_mulLanguage, fun ⟨n, hn⟩ ↦
    (show f = fun x : ℕ+ ↦ f 1 * x ^ n from funext hn) ▸
      (isUnaryStablePreorderPreserving_mulLanguage_const_mul_pow (f 1) n).isUnaryCongPreserving⟩
/-- Characterization of closed finite preimage lattices for all `f : ℕ+ → ℕ+`. -/
theorem isClosedPreimage_preimageLattice_mulLanguage_pnat_iff (f : ℕ+ → ℕ+) :
    (∀ L : Set ℕ+, IsRecognizable mulLanguage L →
      IsClosedPreimage f (preimageLattice mulLanguage L : Set (Set ℕ+))) ↔
      ∃ n : ℕ, ∀ x : ℕ+, f x = f 1 * x ^ n :=
  ⟨fun h ↦ exists_exp_of_closed_preimageLattice fun L hL ↦ isClosedPreimage_iff.mp
    (h L (isRecognizable_mulLanguage_pnat_of_finite hL)) (self_mem_preimageLattice mulLanguage L),
    fun ⟨n, hn⟩ _ hrec ↦ (show f = fun x : ℕ+ ↦ f 1 * x ^ n from funext hn) ▸
      isClosedPreimage_preimageLattice_mulLanguage_const_mul_pow (f 1) n hrec⟩
/-- For non-constant `f : ℕ+ → ℕ+` with `f x = f 1 * x ^ n`, the exponent satisfies `1 ≤ n`. -/
theorem thm_iplX_exponent_pos {f : ℕ+ → ℕ+} (hfnc : ¬ ∃ c : ℕ+, ∀ x : ℕ+, f x = c)
    {n : ℕ} (hf : ∀ x : ℕ+, f x = f 1 * x ^ n) : 1 ≤ n := by
  by_contra hn; exact hfnc ⟨f 1, fun x ↦ by simpa [show n = 0 by omega] using hf x⟩
/-- Theorem `\label{thm:iplX}`: three-way equivalence for non-constant `f : ℕ+ → ℕ+`, proved under
standard Lean axioms only. -/
theorem thm_iplX_tfae {f : ℕ+ → ℕ+} (hfnc : ¬ ∃ c : ℕ+, ∀ x : ℕ+, f x = c) : List.TFAE
    [∀ L : Set ℕ+, IsRecognizable mulLanguage L →
        IsClosedPreimage f (preimageLattice mulLanguage L : Set (Set ℕ+)),
     ∃ n : ℕ, ∀ x : ℕ+, f x = f 1 * x ^ n,
     IsUnaryCongPreserving mulLanguage f ∧ ∀ x : ℕ+, x ∣ f x] := by
  tfae_have 1 ↔ 2 := isClosedPreimage_preimageLattice_mulLanguage_pnat_iff f
  tfae_have 2 → 3 := fun ⟨n, hn⟩ ↦ ⟨(isUnaryCongPreserving_mulLanguage_pnat_iff f).mpr ⟨n, hn⟩,
    fun x ↦ hn x ▸ dvd_mul_of_dvd_right (PNat.dvd_iff.mpr (by
      simpa [PNat.pow_coe] using dvd_pow_self (x : ℕ)
        (by have := thm_iplX_exponent_pos hfnc hn; omega))) (f 1)⟩
  tfae_have 3 → 2 := fun h ↦ (isUnaryCongPreserving_mulLanguage_pnat_iff f).mp h.1
  tfae_finish
/-- Preimage-membership formulation of Theorem `\label{thm:iplX}`. -/
theorem thm_iplX_mem_tfae {f : ℕ+ → ℕ+} (hfnc : ¬ ∃ c : ℕ+, ∀ x : ℕ+, f x = c) : List.TFAE
    [∀ L : Set ℕ+, IsRecognizable mulLanguage L → f ⁻¹' L ∈ preimageLattice mulLanguage L,
     ∃ n : ℕ, ∀ x : ℕ+, f x = f 1 * x ^ n,
     IsUnaryCongPreserving mulLanguage f ∧ ∀ x : ℕ+, x ∣ f x] := by
  have h12 := (thm_iplX_tfae hfnc).out 1 2; have h23 := (thm_iplX_tfae hfnc).out 2 3
  tfae_have 1 → 2 := fun h ↦ exists_exp_of_closed_preimageLattice fun L hL ↦
    h L (isRecognizable_mulLanguage_pnat_of_finite hL)
  tfae_have 2 → 1 := fun h L hrec ↦
    isClosedPreimage_iff.mp (h12.mpr h L hrec) (self_mem_preimageLattice mulLanguage L)
  tfae_have 2 ↔ 3 := h23; tfae_finish
end TheoremIplX

end Papers.arxiv_2608_22424
