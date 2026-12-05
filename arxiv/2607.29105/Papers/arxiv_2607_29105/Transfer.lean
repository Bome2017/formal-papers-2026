module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "The N-Prime Graph
   Question is equivalent to the Prime Graph Question", arXiv:2607.29105,
   https://arxiv.org/abs/2607.29105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29105.Defs

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Transfer of Nontrivial `N`-Prime Arcs

This module formalizes Section 3 (**Proposition 3.1**, `prop:transfer`) of Brecht F. Verbeken,
*The $N$-Prime Graph Question is equivalent to the Prime Graph Question* (`arXiv:2607.29105`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_29105.partialAug_sum_fixed_modEq`: the congruence
  $1 \equiv \sum_{C \in \mathcal{C}_p(G),\, C^r = C} \varepsilon_C(u) \pmod q$ obtained from the
  $\rho$-orbit decomposition of $\mathcal{C}_p(G)$ under $\rho(C) = C^r$.
- `Papers.arxiv_2607_29105.exists_fixed_conjClass_of_conj_zpow`: Proposition 3.1 (first
  conclusion), showing that $C \mapsto C^r$ fixes a conjugacy class $C \in \mathcal{C}_p(G)$.
- `Papers.arxiv_2607_29105.dvd_natCard_normalizer_quot_centralizer_of_fixed_conjClass`:
  for a representative $a$ of a fixed class $C \in \mathcal{C}_p(G)$, the automizer
  $N_G(\langle a \rangle)/C_G(\langle a \rangle)$ and normalizer $N_G(\langle a \rangle)$ have
  cardinality divisible by $q$.
- `Papers.arxiv_2607_29105.transfer_nPrime_arc`, `transfer_nPrime_arc_of_spectrum`:
  Proposition 3.1 (`prop:transfer`), transferring any nontrivial normalized-unit configuration
  $|u| = p$, $|v| = q$, $v^{-1} u v = u^r$, $\mathrm{ord}_p(r) = q$ to the directed arc
  $q \to p$ in $\Gamma_N(G)$.
-/

public section

namespace Papers.arxiv_2607_29105

/-! ### 1. Coprimality and powers of the permutation `ρ` -/

private lemma isCoprime_of_orderOf_zmod_eq_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {r : ℤ} (hord : orderOf (r : ZMod p) = q) : IsCoprime r (p : ℤ) := by
  have hpow : (r : ZMod p) ^ q = 1 := hord ▸ pow_orderOf_eq_one (r : ZMod p)
  have hndvd : ¬ ((p : ℤ) ∣ r) := by
    intro hdvd
    have hrz : (r : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr hdvd
    rw [hrz, zero_pow hq.ne_zero] at hpow
    have : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one hpow
  have hnat : Nat.Coprime r.natAbs p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    exact hndvd (Int.natCast_dvd.mpr hdvd)
  have his : IsCoprime (r.natAbs : ℤ) (p : ℤ) := by
    refine ⟨Nat.gcdA r.natAbs p, Nat.gcdB r.natAbs p, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab r.natAbs p
    rw [hnat] at hbez
    calc
      Nat.gcdA r.natAbs p * (r.natAbs : ℤ) + Nat.gcdB r.natAbs p * (p : ℤ)
          = (r.natAbs : ℤ) * Nat.gcdA r.natAbs p + (p : ℤ) * Nat.gcdB r.natAbs p := by ring
      _ = 1 := by simpa using hbez.symm
  rcases Int.natAbs_eq r with hr | hr
  · rwa [hr]
  · rw [hr]
    exact his.neg_left

private lemma conj_pow_eq_zpow_pow {G : Type*} [Group G] {u v : G} {r : ℤ}
    (hconj : v⁻¹ * u * v = u ^ r) (k : ℕ) :
    (v ^ k)⁻¹ * u * (v ^ k) = u ^ (r ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (v ^ (k + 1))⁻¹ * u * (v ^ (k + 1))
          = v⁻¹ * ((v ^ k)⁻¹ * u * (v ^ k)) * v := by
              rw [pow_succ, mul_inv_rev]
              group
      _ = v⁻¹ * (u ^ (r ^ k)) * v := by rw [ih]
      _ = (v⁻¹ * u * v) ^ (r ^ k) := by
          simpa using (conj_zpow (a := v⁻¹) (b := u) (i := r ^ k)).symm
      _ = (u ^ r) ^ (r ^ k) := by rw [hconj]
      _ = u ^ (r * r ^ k) := (zpow_mul u r (r ^ k)).symm
      _ = u ^ (r ^ (k + 1)) := by rw [pow_succ']

private lemma zmod_pow_eq_one_of_conj_zpow {G : Type*} [Group G] {p q : ℕ}
    {u v : G} (hu_ord : orderOf u = p) (hv_ord : orderOf v = q)
    {r : ℤ} (hconj : v⁻¹ * u * v = u ^ r) :
    (r : ZMod p) ^ q = 1 := by
  have hvq : v ^ q = 1 := hv_ord ▸ pow_orderOf_eq_one v
  have hu_pow : u ^ (r ^ q) = u := by
    rw [← conj_pow_eq_zpow_pow hconj q, hvq, inv_one, one_mul, mul_one]
  have hu_sub : u ^ (r ^ q - 1) = 1 := by
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hu_pow, mul_inv_cancel]
  have hdvd : (p : ℤ) ∣ r ^ q - 1 := by
    rw [← hu_ord]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hu_sub
  have hmod : (r ^ q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := (Int.modEq_iff_dvd.mpr hdvd).symm
  rw [← ZMod.intCast_eq_intCast_iff] at hmod
  simpa using hmod

private lemma zpowPermOfConjClasses_pow_apply {G : Type*} [Group G] {p : ℕ} {r : ℤ}
    (hcop : IsCoprime r (p : ℤ)) (k : ℕ) (C : conjClassesOfOrder G p) :
    (((zpowPermOfConjClasses G hcop ^ k) C : conjClassesOfOrder G p) : ConjClasses G) =
      C.1.zpow (r ^ k) := by
  induction k generalizing C with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, zpowPermOfConjClasses_apply, ih, ConjClasses.zpow_mul,
      pow_succ]

private lemma zpowPermOfConjClasses_pow_eq_one {G : Type*} [Group G] {p q : ℕ} {r : ℤ}
    (hcop : IsCoprime r (p : ℤ)) (hrq : (r : ZMod p) ^ q = 1) :
    zpowPermOfConjClasses G hcop ^ q = 1 := by
  ext C
  simp only [Equiv.Perm.one_apply]
  rw [zpowPermOfConjClasses_pow_apply]
  have hmod : r ^ q ≡ 1 [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using hrq
  rw [← mem_conjClassesOfOrder_iff.mp C.2] at hmod
  rw [ConjClasses.zpow_eq_of_modEq_orderOf hmod, ConjClasses.zpow_one]

/-! ### 2. Orbit constancy and congruence modulo `q` -/

/-- Under the hypotheses of Proposition 3.1, the partial augmentations of `u` over conjugacy
classes of order `p` satisfy the congruence
$1 \equiv \sum_{C \in \mathcal{C}_p(G),\, C^r = C} \varepsilon_C(u) \pmod q$. -/
theorem partialAug_sum_fixed_modEq {G : Type*} [Group G] [Finite G]
    [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    {u v : MonoidAlgebra.normalizedUnits ℤ G} (hu_ord : orderOf u = p)
    (hv_ord : orderOf v = q) {r : ℤ} (hconj : v⁻¹ * u * v = u ^ r)
    (hord_r : orderOf (r : ZMod p) = q) :
    (1 : ℤ) ≡
      ∑ C ∈ (conjClassesOfOrderFinset G p).filter (fun C ↦ C.zpow r = C),
        MonoidAlgebra.classTraceLinearMap ℤ G
          ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C [ZMOD (q : ℤ)] := by
  classical
  have hcop : IsCoprime r (p : ℤ) := isCoprime_of_orderOf_zmod_eq_prime hp hq hord_r
  let ρ : Equiv.Perm (conjClassesOfOrder G p) := zpowPermOfConjClasses G hcop
  have hρq : ρ ^ q = 1 :=
    zpowPermOfConjClasses_pow_eq_one hcop (zmod_pow_eq_one_of_conj_zpow hu_ord hv_ord hconj)
  let f : conjClassesOfOrder G p → ℤ := fun C ↦
    MonoidAlgebra.classTraceLinearMap ℤ G
      ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C.1
  have hu_mem : (u : (MonoidAlgebra ℤ G)ˣ) ∈ MonoidAlgebra.normalizedUnits ℤ G := u.2
  have hu_ord_val : orderOf (u : (MonoidAlgebra ℤ G)ˣ) = p := by
    simpa [Subgroup.orderOf_coe] using hu_ord
  have hf_inv (C : conjClassesOfOrder G p) : f (ρ C) = f C := by
    have h1 :
        MonoidAlgebra.classTraceLinearMap ℤ G
            ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) (ρ C).1 =
          MonoidAlgebra.classTraceLinearMap ℤ G
            ((((v : (MonoidAlgebra ℤ G)ˣ)⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) *
              ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) *
              ((v : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) (ρ C).1 :=
      (partialAug_units_conj (v : (MonoidAlgebra ℤ G)ˣ)
        ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) (ρ C).1).symm
    have h2 :
        ((((v : (MonoidAlgebra ℤ G)ˣ)⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) *
            ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) *
            ((v : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) =
          (((u : (MonoidAlgebra ℤ G)ˣ) ^ r : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) := by
      have hsub := congrArg
        (fun w : MonoidAlgebra.normalizedUnits ℤ G ↦
          ((w : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G))
        hconj
      simpa using hsub
    dsimp [f]
    rw [h1, h2, partialAug_zpow_perm_symm hp hu_mem hu_ord_val hcop (ρ C),
      Equiv.symm_apply_apply]
  have hf_pow (n : ℕ) (C : conjClassesOfOrder G p) : f ((ρ ^ n) C) = f C := by
    induction n generalizing C with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hf_inv, ih]
  have hf_inv_symm (C : conjClassesOfOrder G p) : f (ρ⁻¹ C) = f C := by
    calc
      f (ρ⁻¹ C) = f (ρ (ρ⁻¹ C)) := (hf_inv (ρ⁻¹ C)).symm
      _ = f C := by simp
  have hf_zpow (k : ℤ) (C : conjClassesOfOrder G p) : f ((ρ ^ k) C) = f C := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hf_pow n C
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      induction n generalizing C with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hf_inv_symm, ih]
  have hsum_all : ∑ C : conjClassesOfOrder G p, f C = 1 := by
    refine (Finset.sum_bij (fun (C : conjClassesOfOrder G p) _ ↦ C.1)
      (fun C _ ↦ mem_conjClassesOfOrderFinset_iff.mpr (mem_conjClassesOfOrder_iff.mp C.2))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun C hC ↦ ⟨⟨C, mem_conjClassesOfOrder_iff.mpr (mem_conjClassesOfOrderFinset_iff.mp hC)⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).trans (sum_partialAug_conjClassesOfOrder_eq_one hp hu_mem hu_ord_val)
  let H := Subgroup.zpowers ρ
  let Q := MulAction.orbitRel.Quotient H (conjClassesOfOrder G p)
  let α_fix : Finset (conjClassesOfOrder G p) := Finset.univ.filter fun C ↦ ρ C = C
  let α_move : Finset (conjClassesOfOrder G p) := Finset.univ.filter fun C ↦ ρ C ≠ C
  have hsplit : ∑ C : conjClassesOfOrder G p, f C =
      (∑ C ∈ α_fix, f C) + ∑ C ∈ α_move, f C := by
    simpa [α_fix, α_move] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun C : conjClassesOfOrder G p ↦ ρ C = C) f).symm
  have hmove_dvd : (q : ℤ) ∣ ∑ C ∈ α_move, f C := by
    rw [← Finset.sum_fiberwise (s := α_move) (g := (Quotient.mk'' : conjClassesOfOrder G p → Q))
      (f := f)]
    refine Finset.dvd_sum fun ω _ ↦ ?_
    let Fω := α_move.filter fun C ↦ Quotient.mk'' C = ω
    change (q : ℤ) ∣ ∑ C ∈ Fω, f C
    by_cases hne : Fω.Nonempty
    · obtain ⟨C₀, hC₀⟩ := hne
      have hC₀_move : ρ C₀ ≠ C₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC₀).1).2
      have hC₀_mk : Quotient.mk'' C₀ = ω := (Finset.mem_filter.mp hC₀).2
      have hconst : ∀ C ∈ Fω, f C = f C₀ := by
        intro C hC
        have hmk : Quotient.mk'' C = Quotient.mk'' C₀ :=
          ((Finset.mem_filter.mp hC).2).trans hC₀_mk.symm
        obtain ⟨⟨σ, hσ⟩, hσC⟩ := Quotient.eq''.mp hmk
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
        change (ρ ^ k) C₀ = C at hσC
        rw [← hσC, hf_zpow]
      have hfiber_eq : Fω = Finset.univ.filter (fun C : conjClassesOfOrder G p ↦
          C ∈ MulAction.orbit H C₀) := by
        ext C
        simp only [Fω, α_move, Finset.mem_filter, Finset.mem_univ, true_and,
          MulAction.mem_orbit_iff]
        constructor
        · rintro ⟨_, hmk⟩
          have hmk' : Quotient.mk'' C = Quotient.mk'' C₀ := hmk.trans hC₀_mk.symm
          exact Quotient.eq''.mp hmk'
        · rintro ⟨g, rfl⟩
          refine ⟨?_, ?_⟩
          · intro hfix
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
            have hgC₀ : ρ (g • C₀) = g • C₀ := hfix
            have hcomm : ρ (g • C₀) = g • ρ C₀ := by
              change ρ ((g : Equiv.Perm _) C₀) = (g : Equiv.Perm _) (ρ C₀)
              rw [← hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
                ← zpow_one_add, add_comm, zpow_add_one]
            rw [hcomm] at hgC₀
            exact hC₀_move ((MulAction.injective g) hgC₀)
          · have hmk_eq : (Quotient.mk'' (g • C₀) : Q) = Quotient.mk'' C₀ :=
              Quotient.eq''.mpr ⟨g, rfl⟩
            exact hmk_eq.trans hC₀_mk
      have hcard_orb : Fω.card = q := by
        have hcard_eq : Fω.card = Nat.card (MulAction.orbit H C₀) := by
          rw [hfiber_eq, ← Fintype.card_subtype (fun C ↦ C ∈ MulAction.orbit H C₀),
            Nat.card_eq_fintype_card]
        have hdvd_H : Nat.card (MulAction.orbit H C₀) ∣ Nat.card H := by
          rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H C₀)]
          exact Subgroup.card_quotient_dvd_card (MulAction.stabilizer H C₀)
        have hH_dvd : Nat.card H ∣ q := by
          rw [Nat.card_zpowers]
          exact orderOf_dvd_of_pow_eq_one hρq
        have hdvd_q : Fω.card ∣ q := hcard_eq ▸ hdvd_H.trans hH_dvd
        rcases (Nat.dvd_prime hq).mp hdvd_q with h1 | hq_eq
        · exfalso
          have hρC₀_mem : ρ C₀ ∈ Fω := by
            rw [hfiber_eq, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ⟨⟨ρ, Subgroup.mem_zpowers ρ⟩, rfl⟩⟩
          have hle : Fω.card ≤ 1 := h1.le
          exact hC₀_move (Finset.card_le_one.mp hle (ρ C₀) hρC₀_mem C₀ hC₀)
        · exact hq_eq
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_orb]
      exact dvd_mul_right (q : ℤ) (f C₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact dvd_zero (q : ℤ)
  have hfix_eq :
      ∑ C ∈ α_fix, f C =
        ∑ C ∈ (conjClassesOfOrderFinset G p).filter (fun C ↦ C.zpow r = C),
          MonoidAlgebra.classTraceLinearMap ℤ G
            ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C := by
    refine Finset.sum_bij (fun C _ ↦ C.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    · intro C hC
      simp only [α_fix, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      simp only [Finset.mem_filter, mem_conjClassesOfOrderFinset_iff]
      have hval : C.1.zpow r = C.1 := by
        simpa [ρ] using congrArg Subtype.val hC
      exact ⟨mem_conjClassesOfOrder_iff.mp C.2, hval⟩
    · intro C hC
      simp only [Finset.mem_filter, mem_conjClassesOfOrderFinset_iff] at hC
      refine ⟨⟨C, mem_conjClassesOfOrder_iff.mpr hC.1⟩, ?_, rfl⟩
      simp only [α_fix, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Subtype.ext
      change ((zpowPermOfConjClasses G hcop ⟨C, _⟩ : conjClassesOfOrder G p) : ConjClasses G) = C
      rw [zpowPermOfConjClasses_apply]
      exact hC.2
  rw [hsum_all, hfix_eq] at hsplit
  rw [Int.modEq_iff_dvd]
  have hdiff :
      (∑ C ∈ (conjClassesOfOrderFinset G p).filter (fun C ↦ C.zpow r = C),
        MonoidAlgebra.classTraceLinearMap ℤ G
          ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C) - 1 =
        - ∑ C ∈ α_move, f C := by
    linarith
  rw [hdiff]
  exact dvd_neg.mpr hmove_dvd

/-- **Proposition 3.1** (first assertion): under the assumptions of Proposition 3.1, the
coprime-power map $C \mapsto C^r$ fixes at least one conjugacy class $C \in \mathcal{C}_p(G)$
of elements of order `p` in `G`. -/
theorem exists_fixed_conjClass_of_conj_zpow {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u v : MonoidAlgebra.normalizedUnits ℤ G} (hu_ord : orderOf u = p)
    (hv_ord : orderOf v = q) {r : ℤ} (hconj : v⁻¹ * u * v = u ^ r)
    (hord_r : orderOf (r : ZMod p) = q) :
    ∃ C ∈ conjClassesOfOrder G p, C.zpow r = C := by
  classical
  have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hmod := partialAug_sum_fixed_modEq hp hq hu_ord hv_ord hconj hord_r
  let S := (conjClassesOfOrderFinset G p).filter (fun C : ConjClasses G ↦ C.zpow r = C)
  by_contra hnone
  have hS_empty : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    simp only [S, Finset.mem_filter, mem_conjClassesOfOrderFinset_iff] at hC
    exact hnone ⟨C, mem_conjClassesOfOrder_iff.mpr hC.1, hC.2⟩
  change (1 : ℤ) ≡ ∑ C ∈ S, _ [ZMOD (q : ℤ)] at hmod
  rw [hS_empty, Finset.sum_empty] at hmod
  have hdvd : (q : ℤ) ∣ 1 := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    exact ⟨-t, by linarith⟩
  have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
  exact hq.ne_one (Nat.dvd_one.mp hq1)

/-! ### 3. From a fixed conjugacy class to an `N`-prime arc -/

/-- If a conjugacy class $C \in \mathcal{C}_p(G)$ is fixed by $C \mapsto C^r$ with
$\mathrm{ord}_p(r) = q$ ($p, q$ prime), then any representative $a \in C$ has order `p`, and
both the automizer $N_G(\langle a \rangle)/C_G(\langle a \rangle)$ and normalizer
$N_G(\langle a \rangle)$ have cardinality divisible by `q`. -/
theorem dvd_natCard_normalizer_quot_centralizer_of_fixed_conjClass {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {r : ℤ} (hord_r : orderOf (r : ZMod p) = q)
    {C : ConjClasses G} (hC : C ∈ conjClassesOfOrder G p) (hfix : C.zpow r = C) :
    ∃ a : G, orderOf a = p ∧
      q ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers a : Set G) ⧸
        (Subgroup.zpowers a).normalizerMonoidHom.ker) ∧
      q ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers a : Set G)) := by
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  have ha_ord : orderOf a = p := by
    simpa [mem_conjClassesOfOrder_iff, ConjClasses.orderOf_mk] using hC
  have hcop : IsCoprime r (p : ℤ) := isCoprime_of_orderOf_zmod_eq_prime hp hq hord_r
  obtain ⟨s, t, hst⟩ := hcop
  have ha_gen : (a ^ r) ^ s = a := by
    rw [← zpow_mul]
    have hexp : r * s = 1 + (p : ℤ) * (-t) := by linarith
    rw [hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, ← ha_ord, pow_orderOf_eq_one,
      one_zpow, mul_one]
  have hconj_eq : ConjClasses.mk (a ^ r) = ConjClasses.mk a := by
    simpa [ConjClasses.zpow_mk] using hfix
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj_eq.symm)
  have hc_inv : c⁻¹ * (a ^ r) * c = a := by
    calc
      c⁻¹ * (a ^ r) * c = c⁻¹ * (c * a * c⁻¹) * c := by rw [hc]
      _ = a := by group
  have hc_fwd : c⁻¹ * a * c = a ^ s := by
    calc
      c⁻¹ * a * c = c⁻¹ * ((a ^ r) ^ s) * c := by rw [ha_gen]
      _ = c⁻¹ * (a ^ r) ^ s * (c⁻¹)⁻¹ := by rw [inv_inv]
      _ = ((c⁻¹) * (a ^ r) * (c⁻¹)⁻¹) ^ s :=
          (conj_zpow (a := c⁻¹) (b := a ^ r) (i := s)).symm
      _ = a ^ s := by rw [inv_inv, hc_inv]
  have hc_norm : c ∈ Subgroup.normalizer (Subgroup.zpowers a : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · rintro ⟨k, hk⟩
      change a ^ k = g at hk
      rw [← hk]
      refine ⟨r * k, ?_⟩
      change a ^ (r * k) = c * a ^ k * c⁻¹
      rw [zpow_mul, ← hc, conj_zpow]
    · rintro ⟨k, hk⟩
      change a ^ k = c * g * c⁻¹ at hk
      refine ⟨s * k, ?_⟩
      change a ^ (s * k) = g
      calc
        a ^ (s * k) = (a ^ s) ^ k := zpow_mul a s k
        _ = (c⁻¹ * a * c) ^ k := by rw [hc_fwd]
        _ = ((c⁻¹) * a * (c⁻¹)⁻¹) ^ k := by rw [inv_inv]
        _ = c⁻¹ * a ^ k * (c⁻¹)⁻¹ := conj_zpow
        _ = c⁻¹ * (c * g * c⁻¹) * c := by rw [inv_inv, hk]
        _ = g := by group
  let φ : Subgroup.normalizer (Subgroup.zpowers a : Set G) →*
      MulAut (Subgroup.zpowers a) :=
    (Subgroup.zpowers a).normalizerMonoidHom
  let c₀ : Subgroup.normalizer (Subgroup.zpowers a : Set G) := ⟨c, hc_norm⟩
  let σ : MulAut (Subgroup.zpowers a) := φ c₀
  let a₀ : Subgroup.zpowers a := ⟨a, Subgroup.mem_zpowers a⟩
  have hσa₀ : σ a₀ = a₀ ^ r := by
    apply Subtype.ext
    change c * a * c⁻¹ = ((a₀ ^ r : Subgroup.zpowers a) : G)
    rw [hc]
    simp [a₀]
  have hσ_pow (k : ℕ) : (σ ^ k) a₀ = a₀ ^ (r ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_zpow, hσa₀, ← zpow_mul, mul_comm r (r ^ k),
        pow_succ]
  have hσq : σ ^ q = 1 := by
    ext ⟨g, hg⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hrq : (r : ZMod p) ^ q = 1 := hord_r ▸ pow_orderOf_eq_one (r : ZMod p)
    have hmod : r ^ q ≡ 1 [ZMOD (p : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa using hrq
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hexp : r ^ q = 1 + (p : ℤ) * k := by linarith
    have hfix_a₀ : (σ ^ q) a₀ = a₀ := by
      apply Subtype.ext
      rw [hσ_pow]
      change a ^ (r ^ q) = a
      rw [hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, ← ha_ord, pow_orderOf_eq_one,
        one_zpow, mul_one]
    have hm_eq : (⟨g, hg⟩ : Subgroup.zpowers a) = a₀ ^ m := Subtype.ext hm.symm
    rw [hm_eq, map_zpow, hfix_a₀, MulAut.one_apply]
  have hσ_ne_one : σ ≠ 1 := by
    intro h1
    have hfix_a₀ : σ a₀ = a₀ := by rw [h1, MulAut.one_apply]
    have har : a ^ r = a := by
      simpa [hσa₀, a₀] using congrArg Subtype.val hfix_a₀
    have ha_sub : a ^ (r - 1) = 1 := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, har, mul_inv_cancel]
    have hdvd : (orderOf a : ℤ) ∣ r - 1 := orderOf_dvd_iff_zpow_eq_one.mpr ha_sub
    rw [ha_ord] at hdvd
    have hrz : (r : ZMod p) = 1 := by
      have hmod : (1 : ℤ) ≡ r [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
      rw [← ZMod.intCast_eq_intCast_iff] at hmod
      simpa using hmod.symm
    have hord1 : q = 1 := by
      rw [← hord_r, hrz, orderOf_one]
    exact hq.ne_one hord1
  have : Fact q.Prime := ⟨hq⟩
  have hord_σ : orderOf σ = q := orderOf_eq_prime hσq hσ_ne_one
  have hdvd_range : q ∣ Nat.card φ.range := by
    have hmem : σ ∈ φ.range := ⟨c₀, rfl⟩
    let σ' : φ.range := ⟨σ, hmem⟩
    have hord_σ' : orderOf σ' = q := (Subgroup.orderOf_coe σ').symm.trans hord_σ
    exact hord_σ' ▸ orderOf_dvd_natCard σ'
  have hdvd_quot : q ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers a : Set G) ⧸ φ.ker) := by
    rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  have hdvd_norm : q ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers a : Set G)) := by
    have h1 : orderOf σ ∣ orderOf c₀ := orderOf_map_dvd φ c₀
    rw [hord_σ] at h1
    exact h1.trans (orderOf_dvd_natCard c₀)
  exact ⟨a, ha_ord, hdvd_quot, hdvd_norm⟩

/-- If a conjugacy class $C \in \mathcal{C}_p(G)$ is fixed by $C \mapsto C^r$ with
$\mathrm{ord}_p(r) = q$ for distinct primes $p, q$, then $q \to p$ is an arc of
$\Gamma_N(G)$. -/
theorem nPrimeGraph_adj_of_fixed_conjClass {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {r : ℤ} (hord_r : orderOf (r : ZMod p) = q)
    {C : ConjClasses G} (hC : C ∈ conjClassesOfOrder G p) (hfix : C.zpow r = C) :
    ∃ (hqG : q ∈ Monoid.primeSpectrum G) (hpG : p ∈ Monoid.primeSpectrum G),
      (Group.nPrimeGraph G).Adj ⟨q, hqG⟩ ⟨p, hpG⟩ := by
  obtain ⟨a, ha_ord, _, hdvd_norm⟩ :=
    dvd_natCard_normalizer_quot_centralizer_of_fixed_conjClass hp hq hord_r hC hfix
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' q hdvd_norm
  have hy_coe_ord : orderOf (y : G) = q := (Subgroup.orderOf_coe y).trans hy_ord
  have hpG : p ∈ Monoid.primeSpectrum G :=
    Monoid.mem_primeSpectrum_iff.mpr
      ⟨Monoid.mem_orderSpectrum_iff.mpr ⟨a, isOfFinOrder_of_finite a, ha_ord⟩, hp⟩
  have hqG : q ∈ Monoid.primeSpectrum G :=
    Monoid.mem_primeSpectrum_iff.mpr
      ⟨Monoid.mem_orderSpectrum_iff.mpr ⟨(y : G), isOfFinOrder_of_finite (y : G), hy_coe_ord⟩, hq⟩
  refine ⟨hqG, hpG, Group.nPrimeGraph_adj_of_zpowers hne.symm ha_ord hy_coe_ord y.2⟩

/-! ### 4. Proposition 3.1 (`prop:transfer`) -/

/-- **Proposition 3.1** (`prop:transfer`): let `p` and `q` be distinct primes, and suppose
`u, v ∈ V(ℤG)` satisfy `|u| = p`, `|v| = q`, `v⁻¹ * u * v = u ^ r`, and
`ord_p(r) = q`. Then $C \mapsto C^r$ fixes a conjugacy class of elements of order `p` in `G`, and
consequently $q \to p$ is an arc of $\Gamma_N(G)$. -/
theorem transfer_nPrime_arc {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {u v : MonoidAlgebra.normalizedUnits ℤ G} (hu_ord : orderOf u = p)
    (hv_ord : orderOf v = q) {r : ℤ} (hconj : v⁻¹ * u * v = u ^ r)
    (hord_r : orderOf (r : ZMod p) = q) :
    (∃ C ∈ conjClassesOfOrder G p, C.zpow r = C) ∧
      ∃ (hqG : q ∈ Monoid.primeSpectrum G) (hpG : p ∈ Monoid.primeSpectrum G),
        (Group.nPrimeGraph G).Adj ⟨q, hqG⟩ ⟨p, hpG⟩ := by
  obtain ⟨C, hC, hfix⟩ := exists_fixed_conjClass_of_conj_zpow hp hq hu_ord hv_ord hconj hord_r
  exact ⟨⟨C, hC, hfix⟩, nPrimeGraph_adj_of_fixed_conjClass hp hq hne hord_r hC hfix⟩

/-- Spectrum-indexed form of **Proposition 3.1** (`prop:transfer`): under the hypotheses of
Proposition 3.1 for vertices `p, q : Monoid.primeSpectrum G`, the arc `q → p` lies in
`Group.nPrimeGraph G`. -/
theorem transfer_nPrime_arc_of_spectrum {G : Type*} [Group G] [Finite G]
    {p q : Monoid.primeSpectrum G} (hne : (p : ℕ) ≠ (q : ℕ))
    {u v : MonoidAlgebra.normalizedUnits ℤ G} (hu_ord : orderOf u = (p : ℕ))
    (hv_ord : orderOf v = (q : ℕ)) {r : ℤ} (hconj : v⁻¹ * u * v = u ^ r)
    (hord_r : orderOf (r : ZMod (p : ℕ)) = (q : ℕ)) :
    (Group.nPrimeGraph G).Adj q p := by
  obtain ⟨_, hqG, hpG, hadj⟩ :=
    transfer_nPrime_arc p.2.2 q.2.2 hne hu_ord hv_ord hconj hord_r
  exact hadj

end Papers.arxiv_2607_29105

end
