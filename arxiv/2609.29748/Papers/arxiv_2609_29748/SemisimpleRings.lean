module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29748.SemisimpleRingZeta

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Knopfmacher's Asymptotic Formula and Axiom A for Finite Semisimple Rings

This module completes Section 5, Example 2 (`sec:app`) of Giovanna De Lauri, Dan Fretwell, and
Jack Ye, *"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`), building on
`SemisimpleRingClass` and `SemisimpleRingZeta` under standard Lean axioms.

## Main declarations

- `splitRingClassEquiv`, `splitGe3Equiv`, `elemCount_eq_sum_hyperbolaCount`: factorization of
  $N_{G_{\mathrm{sar}}}(x)$ into Dirichlet hyperbola counts
- `knopfmacher_semisimpleRing_elemCount_asymptotic`: Knopfmacher's (1970) asymptotic formula
  $N_{G_{\mathrm{sar}}}(x) = \alpha_1 x + \alpha_2 x^{1/2} + O(x^{1/3} (\log x)^2)$
- `semisimpleRing_satisfiesAxiomA`: Axiom A witness
  `semisimpleRingArithmeticSemigroup.SatisfiesAxiomA semisimpleRingAlpha1 1 (1 / 2)`

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 5, Example 2):
- Element-counting asymptotic (`N_{G_{sar}}(x) = α₁ x + α₂ x^{1/2} + O(x^{1/3} log² x)`) and
  Axiom A verification: `knopfmacher_semisimpleRing_elemCount_asymptotic`,
  `semisimpleRing_satisfiesAxiomA`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29748

open Filter Asymptotics

/-! ### Knopfmacher's Asymptotic Formula and Axiom A -/

section KnopfmacherAsymptotic

private def primeFactorsFinset (n : ℕ+) : Finset Nat.Primes := n.1.primeFactors.subtype Nat.Prime

private lemma factorization_finsupp_prod (f : Nat.Primes →₀ ℕ) (p : Nat.Primes) :
    (f.prod fun q k ↦ q.val ^ k).factorization p.val = f p := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add a b g ha _ ih =>
    have hprod : ((Finsupp.single a b + g).prod fun q k ↦ q.val ^ k) =
        a.val ^ b * g.prod fun q k ↦ q.val ^ k := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (by simp)]
    have hmul : (a.val ^ b * g.prod fun q k ↦ q.val ^ k).factorization =
        (a.val ^ b).factorization + (g.prod fun q k ↦ q.val ^ k).factorization :=
      Nat.factorization_mul (pow_ne_zero _ a.2.ne_zero)
        (Finset.prod_pos fun q _ ↦ pow_pos q.2.pos _).ne'
    rw [congrArg (fun n ↦ n.factorization p.val) hprod, DFunLike.congr_fun hmul p.val,
      Finsupp.add_apply, a.2.factorization_pow, Finsupp.single_apply, Finsupp.add_apply,
      Finsupp.single_apply, ih]; congr 1
    by_cases hpa : a = p; · subst hpa; simp
    · have hval : a.val ≠ p.val := fun h ↦ hpa (by cases a; cases p; cases h; rfl)
      simp [hpa, hval]

private noncomputable def primesFinsuppEquivPNat : (Nat.Primes →₀ ℕ) ≃ ℕ+ where
  toFun f := ⟨f.prod fun p k ↦ p.val ^ k, Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _⟩
  invFun n := Finsupp.onFinset (primeFactorsFinset n) (fun p ↦ n.1.factorization p.val)
    (fun p hp ↦ Finset.mem_subtype.mpr
      (Nat.mem_primeFactors.mpr ⟨p.2, Nat.dvd_of_factorization_pos hp, n.2.ne_zero⟩))
  left_inv f := Finsupp.ext fun p ↦ by
    dsimp only [Finsupp.onFinset_apply]; exact factorization_finsupp_prod f p
  right_inv n := Subtype.ext <| by
    let g : Nat.Primes →₀ ℕ :=
      Finsupp.onFinset (primeFactorsFinset n) (fun p ↦ n.1.factorization p.val)
        (fun p hp ↦ Finset.mem_subtype.mpr
          (Nat.mem_primeFactors.mpr ⟨p.2, Nat.dvd_of_factorization_pos hp, n.2.ne_zero⟩))
    have hg_pos : 0 < g.prod fun p k ↦ p.val ^ k := Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _
    refine Nat.eq_of_factorization_eq hg_pos.ne' n.2.ne_zero fun q ↦ ?_; by_cases hq : q.Prime
    · exact (factorization_finsupp_prod g ⟨q, hq⟩).trans (Finsupp.onFinset_apply ..)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma primesFinsuppEquivPNat_apply (f : Nat.Primes →₀ ℕ) :
    (primesFinsuppEquivPNat f : ℕ) = f.prod fun p k ↦ p.val ^ k := rfl

private lemma injPair (k : ℕ+) :
    Function.Injective (fun p : Nat.Primes ↦ (⟨1, p, k⟩ : SimpleFiniteRingIndex)) :=
  fun _ _ h ↦ by injection h with _ h2; injection h2

private noncomputable def singlePairClass (k : ℕ+) (f : Nat.Primes →₀ ℕ) :
    FiniteSemisimpleRingClass :=
  FiniteSemisimpleRingClass.ofFinsupp (f.mapDomain fun p ↦ (⟨1, p, k⟩ : SimpleFiniteRingIndex))

private lemma card_singlePairClass (k : ℕ+) (f : Nat.Primes →₀ ℕ) :
    (singlePairClass k f).card = (f.prod fun p n ↦ p.val ^ n) ^ k.val := by
  dsimp only [singlePairClass]
  rw [FiniteSemisimpleRingClass.card_ofFinsupp, Finsupp.prod_mapDomain_index_inj (injPair k),
    Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p _ ↦ by
    simp only [PNat.val_ofNat, Nat.one_pow, mul_one, ← pow_mul]; rw [mul_comm k.val]

private noncomputable def splitPairSubRingClass (k : ℕ+) {P Q : ℕ+ × ℕ+ → Prop}
    (hPQ : ∀ rm, P rm ↔ rm = (k, 1) ∨ Q rm) (hQ : ¬ Q (k, 1)) :
    ℕ+ × SubRingClass Q ≃ SubRingClass P where
  toFun x := ⟨singlePairClass k (primesFinsuppEquivPNat.symm x.1) * x.2.1, fun idx hidx ↦ by
    rw [FiniteSemisimpleRingClass.toFinsupp_mul] at hidx
    rcases Finset.mem_union.mp (Finsupp.support_add hidx) with h1 | h2
    · dsimp only [singlePairClass] at h1
      rw [FiniteSemisimpleRingClass.toFinsupp_ofFinsupp] at h1
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
      exact (hPQ (k, 1)).mpr (Or.inl rfl)
    · exact (hPQ _).mpr (Or.inr (x.2.2 idx h2))⟩
  invFun R := by
    classical
    exact (primesFinsuppEquivPNat (R.1.toFinsupp.comapDomain _ fun _ _ _ _ h ↦ injPair k h),
      ⟨FiniteSemisimpleRingClass.ofFinsupp (R.1.toFinsupp.filter fun idx ↦ Q (idx.2.2, idx.1)),
        fun idx hidx ↦ by
          rw [FiniteSemisimpleRingClass.toFinsupp_ofFinsupp, Finsupp.mem_support_iff,
            Finsupp.filter_apply] at hidx
          split_ifs at hidx with hq; exacts [hq, absurd rfl hidx]⟩)
  left_inv := by
    classical
    rintro ⟨a, R'⟩; let f : Nat.Primes → SimpleFiniteRingIndex := fun q ↦ ⟨1, q, k⟩
    refine Prod.ext (primesFinsuppEquivPNat.symm.injective ?_) (Subtype.ext ?_)
    · rw [Equiv.symm_apply_apply]; ext p; simp only
      have h0 : R'.1 (f p) = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hQ (R'.2 (f p) h)
      rw [Finsupp.comapDomain_apply (hf := (injPair k).injOn),
        FiniteSemisimpleRingClass.toFinsupp_apply, FiniteSemisimpleRingClass.mul_apply,
        singlePairClass, FiniteSemisimpleRingClass.ofFinsupp_apply, h0, add_zero,
        Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) (injPair k).injOn
          (Set.mem_univ _)]
    · ext idx; dsimp only
      rw [FiniteSemisimpleRingClass.ofFinsupp_apply, Finsupp.filter_apply]
      by_cases hq : Q (idx.2.2, idx.1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
        have h0 : (primesFinsuppEquivPNat.symm a).mapDomain f idx = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ by
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h); exact hQ hq
        rw [FiniteSemisimpleRingClass.toFinsupp_apply, FiniteSemisimpleRingClass.mul_apply,
          singlePairClass, FiniteSemisimpleRingClass.ofFinsupp_apply, h0, zero_add]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
        exact (Finsupp.notMem_support_iff.mp fun h ↦ hq (R'.2 idx h)).symm
  right_inv R := by
    classical
    ext ⟨m, p, r⟩; let f : Nat.Primes → SimpleFiniteRingIndex := fun q ↦ ⟨1, q, k⟩
    simp only [Equiv.symm_apply_apply, FiniteSemisimpleRingClass.mul_apply, singlePairClass,
      FiniteSemisimpleRingClass.ofFinsupp_apply]
    by_cases hq : Q (r, m)
    · have h0 : ((R.1.toFinsupp.comapDomain _ fun _ _ _ _ h ↦ injPair k h).mapDomain f)
          ⟨m, p, r⟩ = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ by
          obtain ⟨q, _, hq'⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
          obtain ⟨hm, h2⟩ := Sigma.mk.inj_iff.mp hq'; obtain ⟨_, hr⟩ := Sigma.mk.inj_iff.mp
            (eq_of_heq h2)
          have hr' : k = r := eq_of_heq hr; subst hm hr'; exact hQ hq
      rw [h0, zero_add, Finsupp.filter_apply_pos
        (fun idx : SimpleFiniteRingIndex ↦ Q (idx.2.2, idx.1)) R.1.toFinsupp hq,
        FiniteSemisimpleRingClass.toFinsupp_apply]
    · rw [Finsupp.filter_apply_neg
        (fun idx : SimpleFiniteRingIndex ↦ Q (idx.2.2, idx.1)) R.1.toFinsupp hq, add_zero]
      by_cases hmem : (⟨m, p, r⟩ : SimpleFiniteRingIndex) ∈ R.1.toFinsupp.support
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (((hPQ (r, m)).mp (R.2 ⟨m, p, r⟩ hmem)).resolve_right hq)
        change (Finsupp.mapDomain f _) (f p) = _
        rw [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) (injPair r).injOn
            (Set.mem_univ _), Finsupp.comapDomain_apply (hf := (injPair r).injOn),
          FiniteSemisimpleRingClass.toFinsupp_apply]
      · have h0 : R.1 ⟨m, p, r⟩ = 0 := Finsupp.notMem_support_iff.mp hmem; rw [h0]
        exact Finsupp.notMem_support_iff.mp fun h ↦ by
          obtain ⟨q, hq', hq_eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
          obtain ⟨hm, h2⟩ := Sigma.mk.inj_iff.mp hq_eq
          obtain ⟨hqp, hr⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
          have hr' : k = r := eq_of_heq hr; subst hm hqp hr'
          exact (Finsupp.mem_support_iff.mp hq')
            (by rw [Finsupp.comapDomain_apply (hf := (injPair k).injOn),
              FiniteSemisimpleRingClass.toFinsupp_apply, h0])

private lemma card_splitPairSubRingClass (k : ℕ+) {P Q : ℕ+ × ℕ+ → Prop}
    (hPQ : ∀ rm, P rm ↔ rm = (k, 1) ∨ Q rm) (hQ : ¬ Q (k, 1)) (x : ℕ+ × SubRingClass Q) :
    (splitPairSubRingClass k hPQ hQ x).1.card = x.1.val ^ k.val * x.2.1.card := by
  simp only [splitPairSubRingClass, Equiv.coe_fn_mk, FiniteSemisimpleRingClass.card_mul,
    card_singlePairClass, ← primesFinsuppEquivPNat_apply, primesFinsuppEquivPNat.apply_symm_apply]

private lemma pnat_mul_sq_ge_iff (k r m : ℕ+) (hk_lt4 : k.val < 4) :
    k.val ≤ r.val * m.val ^ 2 ↔ (r, m) = (k, 1) ∨ k.val + 1 ≤ r.val * m.val ^ 2 := by
  refine ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun hk ↦ ?_) (fun hlt ↦ hlt), ?_⟩
  · have hm : m.val = 1 := by
      by_contra hne; have hm_pos : 0 < m.val := m.2; have hm2 : 2 ≤ m.val := by omega
      have h1 : 1 ≤ r.val := r.2
      have hm_sq : 4 ≤ m.val ^ 2 := by nlinarith
      nlinarith
    have hm_eq : m = 1 := PNat.eq hm
    exact Prod.ext (PNat.eq (by rw [hm, one_pow, mul_one] at hk; exact hk.symm)) hm_eq
  · rintro (h | h); · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
    · omega

private noncomputable def splitGe3Equiv : ℕ+ × SubRingClass PairGe4 ≃ SubRingClass PairGe3 :=
  splitPairSubRingClass 3 (fun ⟨r, m⟩ ↦ pnat_mul_sq_ge_iff 3 r m (by norm_num)) (by decide)

private lemma card_splitGe3Equiv (x : ℕ+ × SubRingClass PairGe4) :
    (splitGe3Equiv x).1.card = x.1.val ^ 3 * x.2.1.card := card_splitPairSubRingClass 3 _ _ x

private noncomputable def splitRingClassEquiv :
    ℕ+ × ℕ+ × SubRingClass PairGe3 ≃ FiniteSemisimpleRingClass :=
  let e23 : ℕ+ × SubRingClass PairGe3 ≃ SubRingClass (fun rm ↦ rm ≠ (1, 1)) :=
    splitPairSubRingClass 2 (fun ⟨r, m⟩ ↦ ⟨fun hne ↦
      (pnat_mul_sq_ge_iff 2 r m (by norm_num)).mp (one_lt_rmSq_of_ne_one hne),
      fun h ↦ by rcases h with h | h; · rw [h]; decide
                 · intro h1; simp [h1] at h⟩) (by decide)
  let e12 : ℕ+ × SubRingClass (fun rm ↦ rm ≠ (1, 1)) ≃ SubRingClass (fun _ ↦ True) :=
    splitPairSubRingClass 1
      (fun rm ↦ ⟨fun _ ↦ if h : rm = (1, 1) then Or.inl h else Or.inr h, fun _ ↦ trivial⟩)
      (by simp)
  ((Equiv.prodCongrRight fun _ ↦ e23).trans e12).trans
    ⟨Subtype.val, fun R ↦ ⟨R, fun _ _ ↦ trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_splitRingClassEquiv (x : ℕ+ × ℕ+ × SubRingClass PairGe3) :
    (splitRingClassEquiv x).card = x.1.val * x.2.1.val ^ 2 * x.2.2.1.card := by
  simp only [splitRingClassEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [card_splitPairSubRingClass, Equiv.prodCongrRight_apply, card_splitPairSubRingClass]
  simp [mul_assoc]

private noncomputable def finsetSubRingClass (P : ℕ+ × ℕ+ → Prop) (x : ℝ) :
    Finset (SubRingClass P) :=
  let _ := Classical.decEq SimpleFiniteRingIndex
  @Finset.subtype _ (fun R ↦ ∀ idx ∈ R.toFinsupp.support, P (idx.2.2, idx.1))
    (Classical.decPred _) (semisimpleRingArithmeticSemigroup.elemFinset x)

private lemma mem_finsetSubRingClass {P : ℕ+ × ℕ+ → Prop} {x : ℝ} {R : SubRingClass P} :
    R ∈ finsetSubRingClass P x ↔ (R.1.card : ℝ) ≤ x := by
  simp only [finsetSubRingClass, Finset.mem_subtype,
    semisimpleRingArithmeticSemigroup.mem_elemFinset, norm_semisimpleRingArithmeticSemigroup]

private lemma elemCount_eq_sum_hyperbolaCount {x : ℝ} (hx : 1 ≤ x) :
    (semisimpleRingArithmeticSemigroup.elemCount x : ℝ) =
      ∑ R₃ ∈ finsetSubRingClass PairGe3 x, (hyperbolaCount (x / (R₃.1.card : ℝ)) : ℝ) := by
  classical
  have hmaps : Set.MapsTo (fun R ↦ (splitRingClassEquiv.symm R).2.2)
      ↑(semisimpleRingArithmeticSemigroup.elemFinset x) ↑(finsetSubRingClass PairGe3 x) := by
    intro R hR; rw [Finset.mem_coe, mem_finsetSubRingClass]
    have hRx : (R.card : ℝ) ≤ x := by
      simpa using semisimpleRingArithmeticSemigroup.mem_elemFinset.mp hR
    have hcard : R.card = (splitRingClassEquiv.symm R).1.val *
        (splitRingClassEquiv.symm R).2.1.val ^ 2 * (splitRingClassEquiv.symm R).2.2.1.card := by
      simpa using card_splitRingClassEquiv (splitRingClassEquiv.symm R)
    exact (Nat.cast_le.mpr (by rw [hcard]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos
      (splitRingClassEquiv.symm R).1.2 (Nat.one_le_pow 2 _ (splitRingClassEquiv.symm
        R).2.1.2)))).trans hRx
  rw [NumberTheory.ArithmeticSemigroup.elemCount_def,
    Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun R₃ _ ↦ ?_; rw [Nat.cast_inj, hyperbolaCount_def]
  have hR₃_pos : (0 : ℝ) < (R₃.1.card : ℝ) := Nat.cast_pos.mpr R₃.1.card_pos
  set y := x / (R₃.1.card : ℝ)
  refine Finset.card_bij (fun R _ ↦ ((splitRingClassEquiv.symm R).1.val,
    (splitRingClassEquiv.symm R).2.1.val)) ?_ ?_ ?_
  · intro R hR; set u := splitRingClassEquiv.symm R
    simp only [Finset.mem_filter, semisimpleRingArithmeticSemigroup.mem_elemFinset,
      norm_semisimpleRingArithmeticSemigroup] at hR
    have hcard : R.card = u.1.val * u.2.1.val ^ 2 * R₃.1.card := by
      have hc := card_splitRingClassEquiv u; rwa [Equiv.apply_symm_apply, hR.2] at hc
    have hdiv : ((u.1.val * u.2.1.val ^ 2 : ℕ) : ℝ) ≤ y := by
      rw [le_div_iff₀ hR₃_pos]; have : ((R.card : ℕ) : ℝ) ≤ x := hR.1; rwa [hcard,
        Nat.cast_mul] at this
    have hdiv' : (u.1.val : ℝ) * (u.2.1.val : ℝ) ^ 2 ≤ y := by simpa using hdiv
    have hb1 : u.1.val ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by
      have : (1 : ℝ) ≤ (u.2.1.val : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 _ u.2.1.2
      nlinarith [show (0 : ℝ) ≤ (u.1.val : ℝ) by positivity])
    have hb2 : u.2.1.val ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by
      have : (1 : ℝ) ≤ (u.1.val : ℝ) := by exact_mod_cast u.1.2
      have : (1 : ℝ) ≤ (u.2.1.val : ℝ) := by exact_mod_cast u.2.1.2
      nlinarith)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨u.1.2, hb1⟩, ⟨u.2.1.2, hb2⟩⟩, hdiv⟩
  · intro R₁ hR₁ R₂ hR₂ h; simp only [Finset.mem_filter] at hR₁ hR₂
    exact splitRingClassEquiv.symm.injective (Prod.ext (PNat.eq (congrArg Prod.fst h))
      (Prod.ext (PNat.eq (congrArg Prod.snd h)) (hR₁.2.trans hR₂.2.symm)))
  · rintro ⟨a, b⟩ hab; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    refine ⟨splitRingClassEquiv (⟨a, hab.1.1.1⟩, ⟨b, hab.1.2.1⟩, R₃), ?_, by simp⟩
    simp only [Finset.mem_filter, semisimpleRingArithmeticSemigroup.mem_elemFinset,
      norm_semisimpleRingArithmeticSemigroup, Equiv.symm_apply_apply, and_true]
    rw [card_splitRingClassEquiv]
    have hmul := (le_div_iff₀ hR₃_pos).mp hab.2; push_cast at hmul ⊢; exact hmul

private lemma summable_pairGe4_third :
    Summable (fun R₄ : SubRingClass PairGe4 ↦ (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ))) :=
  (summable_subRingClass (by norm_num : (0 : ℝ) < 1 / 3) (P := PairGe4) fun rm hge4 ↦ by
    have := four_le_rmSq hge4; linarith).1

private lemma sum_pairGe3_rpow_neg_third_le {x : ℝ} (hx : Real.exp 1 ≤ x) :
    (∑ R₃ ∈ finsetSubRingClass PairGe3 x, (R₃.1.card : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      (1 + Real.log x) * ∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ)) := by
  classical
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
  let T₄ := (finsetSubRingClass PairGe3 x).image fun R₃ ↦ (splitGe3Equiv.symm R₃).2
  have hsub : (∑ R₃ ∈ finsetSubRingClass PairGe3 x, (R₃.1.card : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (k : ℝ)⁻¹) *
        ∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (summable_pairGe4_third.sum_le_tsum T₄ fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let toProd (R₃ : SubRingClass PairGe3) : ℕ × SubRingClass PairGe4 :=
      ((splitGe3Equiv.symm R₃).1.val, (splitGe3Equiv.symm R₃).2)
    have hinj : Set.InjOn toProd ↑(finsetSubRingClass PairGe3 x) := fun R₁ _ R₂ _ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact splitGe3Equiv.symm.injective (Prod.ext (PNat.eq
        h1) h2)
    have hsubProd : (finsetSubRingClass PairGe3 x).image toProd ⊆ Finset.Icc 1 ⌊x⌋₊ ×ˢ T₄ := by
      intro p hp; obtain ⟨R₃, hR₃, rfl⟩ := Finset.mem_image.mp hp; set u := splitGe3Equiv.symm R₃
      have hcard := card_splitGe3Equiv u; rw [Equiv.apply_symm_apply] at hcard
      have hk_le : u.1.val ≤ u.1.val ^ 3 :=
        (mul_one _).symm.trans_le ((Nat.mul_le_mul_left _ (Nat.one_le_pow 2 _ u.1.2)).trans_eq
          (pow_succ' u.1.val 2).symm)
      have hc2 : 1 ≤ u.2.1.card := Nat.succ_le_of_lt u.2.1.card_pos
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨u.1.2, (by rw [hcard]; nlinarith
        [hk_le, hc2] : u.1.val ≤ _).trans (Nat.le_floor (mem_finsetSubRingClass.mp hR₃))⟩,
        Finset.mem_image.mpr ⟨R₃, hR₃, rfl⟩⟩
    rw [show (∑ R₃ ∈ finsetSubRingClass PairGe3 x, (R₃.1.card : ℝ) ^ (-(1 / 3 : ℝ))) =
        ∑ p ∈ (finsetSubRingClass PairGe3 x).image toProd,
          (p.1 : ℝ)⁻¹ * (p.2.1.card : ℝ) ^ (-(1 / 3 : ℝ)) by
      rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun R₃ _ ↦ ?_
      have hcard := card_splitGe3Equiv (splitGe3Equiv.symm R₃); rw [Equiv.apply_symm_apply] at hcard
      dsimp only [toProd]; rw [hcard, Nat.cast_mul, Nat.cast_pow,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _), show ((3 : ℕ) : ℝ) * -(1 / 3 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubProd fun _ _ _ ↦ by positivity
  have hharm : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (k : ℝ)⁻¹) ≤ 1 + Real.log x := by
    have hB1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (zero_le_one.trans hx1)).mpr (by simpa using hx1)
    have hind : ∀ N : ℕ, 1 ≤ N → (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ≤ 1 + Real.log N := fun N hN ↦ by
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
        rw [Real.log_div hm0.ne' hm1.ne', show ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          1 - (((m + 1 : ℕ) : ℝ))⁻¹ by push_cast; field_simp [hm1.ne']; ring] at hlog; linarith
    exact (hind ⌊x⌋₊ hB1).trans (add_le_add_right
      (Real.log_le_log (Nat.cast_pos.mpr hB1) (Nat.floor_le (zero_le_one.trans hx1))) 1)
  exact hsub.trans (mul_le_mul_of_nonneg_right hharm (tsum_nonneg fun _ ↦ by positivity))

private lemma tsum_rpow_tail_le {α : ℝ} (hα : 1 < α) (K : ℕ) (hK : 1 ≤ K) :
    (∑' n : ℕ, ((n + K + 1 : ℕ) : ℝ) ^ (-α)) ≤ (1 / (α - 1)) * (K : ℝ) ^ (-(α - 1)) := by
  have hsum : Summable (fun n : ℕ ↦ ((n + K + 1 : ℕ) : ℝ) ^ (-α)) :=
    ((Real.summable_one_div_nat_rpow.mpr hα).comp_injective (add_left_injective (K + 1))).congr
      fun n ↦ by rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), one_div]; congr 2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine le_of_tendsto' hsum.hasSum.tendsto_sum_nat fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, ((n + K + 1 : ℕ) : ℝ) ^ (-α)
      ≤ ∑ n ∈ Finset.range N, ((1 / (α - 1)) * (((n : ℝ) + (K : ℝ)) ^ (-(α - 1))) -
          (1 / (α - 1)) * ((((n + 1 : ℕ) : ℝ) + (K : ℝ)) ^ (-(α - 1)))) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have ha_pos : 0 < (n : ℝ) + (K : ℝ) := by positivity
        have h0 : (0 : ℝ) ∉ Set.uIcc ((n : ℝ) + (K : ℝ)) ((n : ℝ) + (K : ℝ) + 1) := by
          rw [Set.uIcc_of_le (by linarith)]; exact fun h ↦ absurd h.1 (not_le.mpr ha_pos)
        have hmono : ((n + K + 1 : ℕ) : ℝ) ^ (-α) ≤
            ∫ t : ℝ in ((n : ℝ) + (K : ℝ))..((n : ℝ) + (K : ℝ) + 1), t ^ (-α) := by
          rw [show ((n + K + 1 : ℕ) : ℝ) ^ (-α) = ∫ _ : ℝ in
            ((n : ℝ) + (K : ℝ))..((n : ℝ) + (K : ℝ) + 1), ((n + K + 1 : ℕ) : ℝ) ^ (-α) by simp]
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)) fun t ht ↦ ?_
          have ht0 : 0 < t := ha_pos.trans_le ht.1
          rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg ht0.le]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow ht0.le (by push_cast; linarith [ht.2]) (by linarith))
        have hint : (∫ t : ℝ in ((n : ℝ) + (K : ℝ))..((n : ℝ) + (K : ℝ) + 1), t ^ (-α)) =
            (1 / (α - 1)) * (((n : ℝ) + (K : ℝ)) ^ (-(α - 1))) -
              (1 / (α - 1)) * ((((n + 1 : ℕ) : ℝ) + (K : ℝ)) ^ (-(α - 1))) := by
          rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -α + 1 = -(α - 1) by ring,
            show (((n + 1 : ℕ) : ℝ) + (K : ℝ)) = (n : ℝ) + (K : ℝ) + 1 by push_cast; ring]
          field_simp [(by linarith : α - 1 ≠ 0)]; ring
        linarith
    _ = (1 / (α - 1)) * (((0 : ℕ) + (K : ℝ)) ^ (-(α - 1))) -
          (1 / (α - 1)) * (((N : ℝ) + (K : ℝ)) ^ (-(α - 1))) :=
        Finset.sum_range_sub' (fun j : ℕ ↦ (1 / (α - 1)) * (((j : ℝ) + (K : ℝ)) ^ (-(α - 1)))) N
    _ ≤ (1 / (α - 1)) * (K : ℝ) ^ (-(α - 1)) := by
        have : 0 ≤ (1 / (α - 1)) * (((N : ℝ) + (K : ℝ)) ^ (-(α - 1))) := by positivity
        simp only [Nat.cast_zero, zero_add]; linarith

private lemma tsum_pairGe3_eq_mul_realZeta {s : ℝ} (hs : 1 / 3 < s) :
    (∑' R₃ : SubRingClass PairGe3, (R₃.1.card : ℝ) ^ (-s)) =
      (∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-s)) * realZeta (3 * s) := by
  have hs0 : 0 < s := by linarith
  rw [(summable_subRingClass hs0 (P := PairGe3) fun rm h ↦ by
        have := three_le_rmSq h; nlinarith).2,
      (summable_subRingClass hs0 (P := PairGe4) fun rm h ↦ by
        have := four_le_rmSq h; nlinarith).2]
  have hext := tprod_realZeta_extract (P := PairGe3) (Q := PairGe4) hs0 (3, 1) (by decide)
    (fun ⟨r, m⟩ ↦ ⟨fun hge4 ↦ ⟨by rw [pairGe4_iff] at hge4; rw [pairGe3_iff]; omega,
        fun h3 ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rw [pairGe4_iff] at hge4; simp at hge4⟩,
      fun ⟨hgt2, hne3⟩ ↦ ((pnat_mul_sq_ge_iff 3 r m (by norm_num)).mp hgt2).resolve_left hne3⟩)
    (fun rm hgt2 ↦ by have := three_le_rmSq hgt2; nlinarith)
  rw [hext, mul_comm]; congr 2; rw [rmSq_apply]; norm_num

private lemma tsum_pairGe3_tail_le {s : ℝ} (hs_lo : 1 / 3 < s) {x : ℝ} (hx : 1 ≤ x) :
    (∑' R₃ : SubRingClass PairGe3, (R₃.1.card : ℝ) ^ (-s)) -
        (∑ R₃ ∈ finsetSubRingClass PairGe3 x, (R₃.1.card : ℝ) ^ (-s)) ≤
      (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) *
        (∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ))) *
        x ^ (-(s - 1 / 3)) := by
  classical
  have hs0 : 0 < s := by linarith
  have h3s1 : 1 < 3 * s := by linarith
  have htsum_k_eq : (∑' k : ℕ+, (k : ℝ) ^ (-(3 * s))) = realZeta (3 * s) := by
    rw [realZeta_eq_tsum h3s1, ← (Real.summable_one_div_nat_rpow.mpr h3s1).sum_add_tsum_nat_add 1,
      Finset.sum_range_one, show (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (3 * s) = 0 by
        simp [Real.zero_rpow (by linarith : 3 * s ≠ 0)], zero_add,
      ← (Equiv.mk (fun n : ℕ ↦ Nat.succPNat n) (fun k : ℕ+ ↦ (k : ℕ) - 1)
        (fun _ ↦ by simp) (fun k ↦ PNat.eq (Nat.sub_add_cancel k.2))).tsum_eq]
    exact tsum_congr fun n ↦ by
      dsimp only [Equiv.coe_fn_mk, Nat.succPNat_coe]
      rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
  let S₄ := finsetSubRingClass PairGe4 x
  let limK (R₄ : SubRingClass PairGe4) : ℕ := ⌊(x / (R₄.1.card : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  have hfin_split : (∑ R₄ ∈ S₄, (R₄.1.card : ℝ) ^ (-s) *
        ∑ k ∈ Finset.Icc 1 (limK R₄), (k : ℝ) ^ (-(3 * s))) ≤
      ∑ R₃ ∈ finsetSubRingClass PairGe3 x, (R₃.1.card : ℝ) ^ (-s) := by
    let pairs := S₄.sigma fun R₄ ↦ Finset.Icc 1 (limK R₄)
    let toR₃ (p : Σ _ : SubRingClass PairGe4, ℕ) : SubRingClass PairGe3 :=
      splitGe3Equiv (⟨max p.2 1, Nat.zero_lt_of_lt
        (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _))⟩, p.1)
    have hinj : Set.InjOn toR₃ ↑pairs := fun ⟨R₁, k₁⟩ hk₁ ⟨R₂, k₂⟩ hk₂ h ↦ by
      simp only [Finset.mem_coe, pairs, Finset.mem_sigma, Finset.mem_Icc] at hk₁ hk₂
      have h1 := splitGe3Equiv.injective h
      have hk_eq : k₁ = k₂ := by
        simpa [Nat.max_eq_left hk₁.2.1, Nat.max_eq_left hk₂.2.1] using
          congrArg PNat.val (congrArg Prod.fst h1)
      have hR_eq : R₁ = R₂ := congrArg Prod.snd h1; subst hR_eq hk_eq; rfl
    have hsub3 : pairs.image toR₃ ⊆ finsetSubRingClass PairGe3 x := by
      intro R₃ hR₃; obtain ⟨⟨R₄, k⟩, hp, rfl⟩ := Finset.mem_image.mp hR₃
      simp only [pairs, Finset.mem_sigma, Finset.mem_Icc] at hp
      rw [mem_finsetSubRingClass, card_splitGe3Equiv, Nat.cast_mul, Nat.cast_pow,
        ← le_div_iff₀ (Nat.cast_pos.mpr R₄.1.card_pos)]
      simp only [PNat.mk_coe, Nat.max_eq_left hp.2.1]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((Nat.le_floor_iff (by positivity)).mp hp.2.2) 3).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
    rw [show (∑ R₄ ∈ S₄, (R₄.1.card : ℝ) ^ (-s) *
          ∑ k ∈ Finset.Icc 1 (limK R₄), (k : ℝ) ^ (-(3 * s))) =
        ∑ R₃ ∈ pairs.image toR₃, (R₃.1.card : ℝ) ^ (-s) by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sigma S₄ (fun R₄ ↦ Finset.Icc 1 (limK R₄))
        (fun p ↦ (p.1.1.card : ℝ) ^ (-s) * (p.2 : ℝ) ^ (-(3 * s))), Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [pairs, Finset.mem_sigma, Finset.mem_Icc] at hp
      dsimp only [toR₃]; rw [card_splitGe3Equiv, Nat.cast_mul, Nat.cast_pow,
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
      simp only [PNat.mk_coe, Nat.max_eq_left hp.2.1]; congr 2; push_cast; ring]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ by positivity
  let tailK (R₄ : SubRingClass PairGe4) : ℝ := (∑' k : ℕ+, (k : ℝ) ^ (-(3 * s))) -
    if R₄ ∈ S₄ then ∑ k ∈ Finset.Icc 1 (limK R₄), (k : ℝ) ^ (-(3 * s)) else 0
  have htail_bound (R₄ : SubRingClass PairGe4) : (R₄.1.card : ℝ) ^ (-s) * tailK R₄ ≤
      (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) * x ^ (-(s - 1 / 3)) *
        (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hn4_pos : (0 : ℝ) < (R₄.1.card : ℝ) := Nat.cast_pos.mpr R₄.1.card_pos
    set y := x / (R₄.1.card : ℝ); have hy_pos : 0 < y := div_pos (by linarith) hn4_pos
    have hpow_fac : y ^ (-(s - 1 / 3)) * (R₄.1.card : ℝ) ^ (-s) =
        x ^ (-(s - 1 / 3)) * (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [y]; rw [Real.div_rpow (by linarith) hn4_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hn4_pos.le, mul_assoc, ← Real.rpow_add hn4_pos]; congr 2; ring
    suffices htailK : tailK R₄ ≤
        (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) * y ^ (-(s - 1 / 3)) by
      refine (mul_le_mul_of_nonneg_left htailK (by positivity)).trans_eq ?_
      calc (R₄.1.card : ℝ) ^ (-s) *
              ((realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) * y ^ (-(s - 1 / 3)))
          = (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) *
              (y ^ (-(s - 1 / 3)) * (R₄.1.card : ℝ) ^ (-s)) := by ring
        _ = _ := by rw [hpow_fac]; ring
    have hz_pos : 0 ≤ realZeta (3 * s) := (zero_lt_one.trans (one_lt_realZeta h3s1)).le
    by_cases hmem : R₄ ∈ S₄
    · have hy_ge1 : 1 ≤ y := (one_le_div hn4_pos).mpr (mem_finsetSubRingClass.mp hmem)
      set K := limK R₄; have hK1 : 1 ≤ K := (Nat.le_floor_iff (by positivity)).mpr
        (by simpa using Real.one_le_rpow hy_ge1 (by norm_num))
      have h2K : y ^ (1 / 3 : ℝ) ≤ 2 * (K : ℝ) := by
        have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
        linarith [Nat.lt_floor_add_one (y ^ (1 / 3 : ℝ))]
      dsimp only [tailK]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
        show (∑' k : ℕ+, (k : ℝ) ^ (-(3 * s))) - (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(3 * s))) =
          ∑' n : ℕ, ((n + K + 1 : ℕ) : ℝ) ^ (-(3 * s)) by
          rw [htsum_k_eq, realZeta_eq_tsum h3s1,
            ← (Real.summable_one_div_nat_rpow.mpr h3s1).sum_add_tsum_nat_add (K + 1),
            show ∑ n ∈ Finset.range (K + 1), (1 : ℝ) / (n : ℝ) ^ (3 * s) =
              ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(3 * s)) by
                rw [sum_range_succ_eq_sum_Icc K _ (by simp [Real.zero_rpow (by linarith : 3 * s ≠
                  0)])]
                exact Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Real.rpow_neg (Nat.cast_nonneg _), one_div],
            add_sub_cancel_left]
          exact tsum_congr fun n ↦ by
            rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]; congr 2]
      have hK_pow : (K : ℝ) ^ (-(3 * s - 1)) ≤ 2 ^ (3 * s - 1) * y ^ (-(s - 1 / 3)) := by
        have h1 : (2 * (K : ℝ)) ^ (-(3 * s - 1)) ≤ (y ^ (1 / 3 : ℝ)) ^ (-(3 * s - 1)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h2K (by linarith))
        rw [show (y ^ (1 / 3 : ℝ)) ^ (-(3 * s - 1)) = y ^ (-(s - 1 / 3)) by
          rw [← Real.rpow_mul hy_pos.le]; congr 1; ring,
          Real.mul_rpow zero_le_two (Nat.cast_nonneg _), Real.rpow_neg zero_le_two,
          inv_mul_le_iff₀ (by positivity)] at h1; linarith
      have hy_pow_pos : 0 ≤ y ^ (-(s - 1 / 3)) := by positivity
      calc (∑' n : ℕ, ((n + K + 1 : ℕ) : ℝ) ^ (-(3 * s)))
          ≤ (1 / (3 * s - 1)) * (K : ℝ) ^ (-(3 * s - 1)) := tsum_rpow_tail_le h3s1 K hK1
        _ ≤ (1 / (3 * s - 1)) * (2 ^ (3 * s - 1) * y ^ (-(s - 1 / 3))) :=
            mul_le_mul_of_nonneg_left hK_pow (by positivity)
        _ ≤ (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) * y ^ (-(s - 1 / 3)) := by
            have : (1 / (3 * s - 1)) * (2 ^ (3 * s - 1) * y ^ (-(s - 1 / 3))) =
                (2 ^ (3 * s - 1) / (3 * s - 1)) * y ^ (-(s - 1 / 3)) := by ring
            nlinarith
    · dsimp only [tailK]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, sub_zero, htsum_k_eq]
      have hy_lt1 : y < 1 := by
        by_contra hge1; push Not at hge1; exact hmem (mem_finsetSubRingClass.mpr
          (by have h1 := (le_div_iff₀ hn4_pos).mp (by simpa [y] using hge1); linarith))
      have hpow_ge1 : 1 ≤ y ^ (-(s - 1 / 3)) := by
        rw [Real.rpow_neg hy_pos.le]
        exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hy_pos.le hy_lt1.le (by linarith))
      have : 0 ≤ 2 ^ (3 * s - 1) / (3 * s - 1) := by positivity
      nlinarith
  have hsum_R₄_all : Summable (fun R₄ : SubRingClass PairGe4 ↦
      (R₄.1.card : ℝ) ^ (-s) * ∑' k : ℕ+, (k : ℝ) ^ (-(3 * s))) :=
    (summable_subRingClass hs0 (P := PairGe4) fun rm h ↦ by
      have := four_le_rmSq h; nlinarith).1.mul_right _
  have hsum_R₄_fin : Summable (fun R₄ : SubRingClass PairGe4 ↦ (R₄.1.card : ℝ) ^ (-s) *
      if R₄ ∈ S₄ then ∑ k ∈ Finset.Icc 1 (limK R₄), (k : ℝ) ^ (-(3 * s)) else 0) :=
    summable_of_ne_finset_zero (s := S₄) fun R₄ hR₄ ↦ by simp [hR₄]
  have htsum_fin : (∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-s) *
      if R₄ ∈ S₄ then ∑ k ∈ Finset.Icc 1 (limK R₄), (k : ℝ) ^ (-(3 * s)) else 0) =
      ∑ R₄ ∈ S₄, (R₄.1.card : ℝ) ^ (-s) * ∑ k ∈ Finset.Icc 1 (limK R₄), (k : ℝ) ^ (-(3 * s)) := by
    rw [tsum_eq_sum (s := S₄) (fun R₄ hR₄ ↦ by simp [hR₄])]
    exact Finset.sum_congr rfl fun _ hR₄ ↦ by simp [hR₄]
  calc (∑' R₃ : SubRingClass PairGe3, (R₃.1.card : ℝ) ^ (-s)) -
        (∑ R₃ ∈ finsetSubRingClass PairGe3 x, (R₃.1.card : ℝ) ^ (-s))
      ≤ (∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-s) * ∑' k : ℕ+, (k : ℝ) ^ (-(3 * s))) -
          (∑ R₄ ∈ S₄, (R₄.1.card : ℝ) ^ (-s) *
            ∑ k ∈ Finset.Icc 1 (limK R₄), (k : ℝ) ^ (-(3 * s))) := by
        rw [tsum_pairGe3_eq_mul_realZeta hs_lo, htsum_k_eq, tsum_mul_right]; linarith
    _ = ∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-s) * tailK R₄ := by
        rw [← htsum_fin, ← hsum_R₄_all.tsum_sub hsum_R₄_fin]
        exact tsum_congr fun _ ↦ by dsimp only [tailK]; ring
    _ ≤ ∑' R₄ : SubRingClass PairGe4, (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) *
          x ^ (-(s - 1 / 3)) * (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Summable.tsum_le_tsum htail_bound
          (hsum_R₄_all.sub hsum_R₄_fin |>.congr fun _ ↦ by dsimp only [tailK]; ring)
          (summable_pairGe4_third.mul_left _)
    _ = (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) *
          (∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ))) *
          x ^ (-(s - 1 / 3)) := by rw [tsum_mul_left]; ring

private lemma abs_sub3_sub3_le (a b c a' b' c' : ℝ) :
    |(a - b - c) - (a' - b' - c')| ≤ |a - a'| + |b - b'| + |c - c'| := by
  have h1 := abs_add_le ((a - a') - (b - b')) (-(c - c'))
  have h2 := abs_add_le (a - a') (-(b - b')); rw [abs_neg, ← sub_eq_add_neg] at h1 h2
  rw [show (a - b - c) - (a' - b' - c') = ((a - a') - (b - b')) - (c - c') by ring]; linarith

/-- **Knopfmacher's asymptotic formula (1970)**: the number $N_{G_{\mathrm{sar}}}(x)$ of
isomorphism classes of finite semisimple associative rings of cardinality at most `x` satisfies
$$N_{G_{\mathrm{sar}}}(x) = \alpha_1 x + \alpha_2 x^{1/2} + O\!\left(x^{1/3} (\log x)^2\right)$$
as $x \to \infty$. -/
theorem knopfmacher_semisimpleRing_elemCount_asymptotic :
    (fun x : ℝ ↦ (semisimpleRingArithmeticSemigroup.elemCount x : ℝ) -
      semisimpleRingAlpha1 * x - semisimpleRingAlpha2 * x ^ (1 / 2 : ℝ)) =O[atTop]
    fun x : ℝ ↦ x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2 := by
  let M₄ : ℝ := ∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ))
  have hM₄_nonneg : 0 ≤ M₄ := tsum_nonneg fun _ ↦ by positivity
  let K (s : ℝ) : ℝ := (realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) * M₄
  let C₁ : ℝ := |(riemannZeta 2).re| * K 1; let C₂ : ℝ := |(riemannZeta (1 / 2)).re| * K (1 / 2)
  refine Asymptotics.IsBigO.of_bound (24 * M₄ + C₁ + C₂) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx; have hx0 : 0 < x := by linarith
  have hx13_nonneg : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hlog1 : 1 ≤ Real.log x :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx)
  have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    elemCount_eq_sum_hyperbolaCount hx1, ← tsum_subRingClass_ge3_one, ← tsum_subRingClass_ge3_half]
  set S₃ := finsetSubRingClass PairGe3 x
  let H := ∑ R₃ ∈ S₃, (hyperbolaCount (x / (R₃.1.card : ℝ)) : ℝ)
  let T₁ := ∑' R₃ : SubRingClass PairGe3, (R₃.1.card : ℝ)⁻¹
  let S₁ := ∑ R₃ ∈ S₃, (R₃.1.card : ℝ)⁻¹
  let T₂ := ∑' R₃ : SubRingClass PairGe3, (R₃.1.card : ℝ) ^ (-(1 / 2 : ℝ))
  let S₂ := ∑ R₃ ∈ S₃, (R₃.1.card : ℝ) ^ (-(1 / 2 : ℝ))
  have hsum_hyp :
      |H - (riemannZeta 2).re * x * S₁ - (riemannZeta (1 / 2)).re * x ^ (1 / 2 : ℝ) * S₂| ≤
      24 * M₄ * x ^ (1 / 3 : ℝ) * Real.log x := by
    rw [show H - (riemannZeta 2).re * x * S₁ - (riemannZeta (1 / 2)).re * x ^ (1 / 2 : ℝ) * S₂ =
      ∑ R₃ ∈ S₃, ((hyperbolaCount (x / (R₃.1.card : ℝ)) : ℝ) -
        (riemannZeta 2).re * (x / (R₃.1.card : ℝ)) -
        (riemannZeta (1 / 2)).re * (x / (R₃.1.card : ℝ)) ^ (1 / 2 : ℝ)) by
      dsimp only [H, S₁, S₂]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun R₃ _ ↦ by
        rw [Real.div_rpow hx0.le (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]; ring]
    calc _ ≤ ∑ R₃ ∈ S₃, |(hyperbolaCount (x / (R₃.1.card : ℝ)) : ℝ) -
            (riemannZeta 2).re * (x / (R₃.1.card : ℝ)) -
            (riemannZeta (1 / 2)).re * (x / (R₃.1.card : ℝ)) ^ (1 / 2 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ R₃ ∈ S₃, 12 * (x / (R₃.1.card : ℝ)) ^ (1 / 3 : ℝ) := Finset.sum_le_sum fun R₃ hR₃ ↦
          hyperbolaCount_asymptotic
            ((one_le_div (Nat.cast_pos.mpr R₃.1.card_pos)).mpr (mem_finsetSubRingClass.mp hR₃))
      _ = 12 * x ^ (1 / 3 : ℝ) * ∑ R₃ ∈ S₃, (R₃.1.card : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R₃ _ ↦ by
            rw [Real.div_rpow hx0.le (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]; ring
      _ ≤ 12 * x ^ (1 / 3 : ℝ) * ((1 + Real.log x) * M₄) :=
          mul_le_mul_of_nonneg_left (sum_pairGe3_rpow_neg_third_le hx) (by positivity)
      _ ≤ 12 * (x ^ (1 / 3 : ℝ) * M₄) * (2 * Real.log x) := by
          rw [show 12 * x ^ (1 / 3 : ℝ) * ((1 + Real.log x) * M₄) =
            12 * (x ^ (1 / 3 : ℝ) * M₄) * (1 + Real.log x) by ring]; gcongr; linarith
      _ = 24 * M₄ * x ^ (1 / 3 : ℝ) * Real.log x := by ring
  have htail_s (s : ℝ) (hs : 1 / 3 < s) (c : ℝ) :
      |c * x ^ s * ((∑' R₃ : SubRingClass PairGe3, (R₃.1.card : ℝ) ^ (-s)) -
        ∑ R₃ ∈ S₃, (R₃.1.card : ℝ) ^ (-s))| ≤ |c| * K s * x ^ (1 / 3 : ℝ) := by
    have hsum := (summable_subRingClass (by linarith : 0 < s) (P := PairGe3) fun rm h ↦ by
      have := three_le_rmSq h; nlinarith).1
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_nonneg (sub_nonneg.mpr (hsum.sum_le_tsum S₃ fun _ _ ↦ by positivity))]
    refine (mul_le_mul_of_nonneg_left (tsum_pairGe3_tail_le hs hx1) (by positivity)).trans_eq ?_
    calc |c| * x ^ s * ((realZeta (3 * s) + 2 ^ (3 * s - 1) / (3 * s - 1)) *
            (∑' R₄ : SubRingClass PairGe4, (R₄.1.card : ℝ) ^ (-(1 / 3 : ℝ))) * x ^ (-(s - 1 / 3)))
        = |c| * K s * (x ^ s * x ^ (-(s - 1 / 3))) := by dsimp only [K, M₄]; ring
      _ = |c| * K s * x ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hx0]; congr 2; ring
  have htail1 : |(riemannZeta 2).re * x * (T₁ - S₁)| ≤ C₁ * x ^ (1 / 3 : ℝ) := by
    simpa [T₁, S₁, C₁, Real.rpow_neg_one, Real.rpow_one] using htail_s 1 (by norm_num) _
  have htail2 : |(riemannZeta (1 / 2)).re * x ^ (1 / 2 : ℝ) * (T₂ - S₂)| ≤ C₂ * x ^ (1 / 3 : ℝ) :=
    htail_s (1 / 2) (by norm_num) _
  have hK_nonneg (s : ℝ) (hs : 1 / 3 < s) : 0 ≤ K s :=
    mul_nonneg (add_nonneg (zero_lt_one.trans (one_lt_realZeta (by linarith))).le
      (div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith))) hM₄_nonneg
  have htri :
      |H - ((riemannZeta 2).re * T₁) * x - ((riemannZeta (1 / 2)).re * T₂) * x ^ (1 / 2 : ℝ)| ≤
      24 * M₄ * x ^ (1 / 3 : ℝ) * Real.log x + C₁ * x ^ (1 / 3 : ℝ) + C₂ * x ^ (1 / 3 : ℝ) := by
    rw [show H - ((riemannZeta 2).re * T₁) * x - ((riemannZeta (1 / 2)).re * T₂) * x ^ (1 / 2 : ℝ) =
      (H - (riemannZeta 2).re * x * S₁ - (riemannZeta (1 / 2)).re * x ^ (1 / 2 : ℝ) * S₂) -
        ((riemannZeta 2).re * x * (T₁ - S₁)) -
        ((riemannZeta (1 / 2)).re * x ^ (1 / 2 : ℝ) * (T₂ - S₂)) by ring]
    have h0 := abs_sub3_sub3_le
      (H - (riemannZeta 2).re * x * S₁ - (riemannZeta (1 / 2)).re * x ^ (1 / 2 : ℝ) * S₂)
      ((riemannZeta 2).re * x * (T₁ - S₁)) ((riemannZeta (1 / 2)).re * x ^ (1 / 2 : ℝ) * (T₂ - S₂))
      0 0 0
    simp only [sub_zero] at h0; exact h0.trans (add_le_add (add_le_add hsum_hyp htail1) htail2)
  have hx13_le : x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2 :=
    le_mul_of_one_le_right hx13_nonneg (hlog1.trans hlog_sq)
  have h24_le : 24 * M₄ * x ^ (1 / 3 : ℝ) * Real.log x ≤
      24 * M₄ * x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_left hlog_sq (mul_nonneg (mul_nonneg (by norm_num) hM₄_nonneg) hx13_nonneg)
  have hC1_le : C₁ * x ^ (1 / 3 : ℝ) ≤ C₁ * (x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2) :=
    mul_le_mul_of_nonneg_left hx13_le (mul_nonneg (abs_nonneg _) (hK_nonneg 1 (by norm_num)))
  have hC2_le : C₂ * x ^ (1 / 3 : ℝ) ≤ C₂ * (x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2) :=
    mul_le_mul_of_nonneg_left hx13_le (mul_nonneg (abs_nonneg _) (hK_nonneg (1 / 2) (by norm_num)))
  linarith [show (24 * M₄ + C₁ + C₂) * (x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2) =
    24 * M₄ * x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2 + C₁ * (x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2) +
    C₂ * (x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2) by ring]

/-- The arithmetic semigroup $G_{\mathrm{sar}}$ of isomorphism classes of finite semisimple
associative rings satisfies Knopfmacher's Axiom A with
$A = \alpha_1 = \prod_{(r, m) \neq (1, 1)} \zeta(r m^2)$, $\delta = 1$, and $\eta = 1/2$. -/
theorem semisimpleRing_satisfiesAxiomA :
    semisimpleRingArithmeticSemigroup.SatisfiesAxiomA semisimpleRingAlpha1 1 (1 / 2) := by
  rw [NumberTheory.ArithmeticSemigroup.satisfiesAxiomA_iff]
  refine ⟨semisimpleRingAlpha1_pos, zero_lt_one, by norm_num, by norm_num, ?_⟩
  have hlog_sq_o : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] fun x : ℝ ↦ x ^ (1 / 6 : ℝ) :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 6)).congr'
      (Eventually.of_forall fun x ↦ Real.rpow_two (Real.log x)) EventuallyEq.rfl
  have herr_o : (fun x : ℝ ↦ x ^ (1 / 3 : ℝ) * (Real.log x) ^ 2) =o[atTop]
      fun x : ℝ ↦ x ^ (1 / 2 : ℝ) := by
    refine ((isBigO_refl (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) atTop).mul_isLittleO hlog_sq_o).congr'
      EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [← Real.rpow_add hx]; norm_num
  rw [show (fun x : ℝ ↦ (semisimpleRingArithmeticSemigroup.elemCount x : ℝ) -
      semisimpleRingAlpha1 * x ^ (1 : ℝ)) =
      fun x : ℝ ↦ ((semisimpleRingArithmeticSemigroup.elemCount x : ℝ) -
        semisimpleRingAlpha1 * x - semisimpleRingAlpha2 * x ^ (1 / 2 : ℝ)) +
        semisimpleRingAlpha2 * x ^ (1 / 2 : ℝ) from funext fun x ↦ by rw [Real.rpow_one]; ring]
  exact (knopfmacher_semisimpleRing_elemCount_asymptotic.trans_isLittleO herr_o).isBigO.add
    ((isBigO_refl (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop).const_mul_left semisimpleRingAlpha2)

end KnopfmacherAsymptotic

end Papers.arxiv_2609_29748
