module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "A set theoretic
   version of equations on groups", arXiv:2603.27026 (v1), https://arxiv.org/abs/2603.27026v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2603_27026.Defs

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_27026.GeneralEquations

/-!
# Open Problem 1, Finite Abelian Groups (Theorem 2.6), and Class $\mathcal{D}$

This module formalizes lines 119--123 and 153--180 of Mihai-Silviu Lazorec,
*A set theoretic version of equations on groups*, `arXiv:2603.27026v1`.

We cover:
- **Open Problem 1 & coset-divisibility remark**: `normalizerRootSumDivisibilityProperty` and
  `coset_divisibility_implies_normalizer_sum_divisible`.
- **Theorem 2.6 (finite abelian groups)**: `theorem2_6_ker_card`, `theorem2_6`,
  `exists_sylow_cyclic_decomposition_theorem2_6`, and `finite_abelian_isDivisiblePowerGroup`.
- **Open Problem 2 ($A_G$, $\mathcal{D}$) and $D_8$ counterexample**: `admissiblePairs`,
  `isDivisiblePowerGroup_iff_admissiblePairs`, and `dihedralFour_not_isDivisiblePowerGroup`.
- **Minimal non-abelian groups in $\mathcal{D}$**: `not_isDivisiblePowerGroup_of_card_lt_sixteen`
  showing no non-abelian group of order $< 16$ belongs to $\mathcal{D}$, together with
  `C2SqSemidirectC4` ($C_2^2 \rtimes C_4$), `C4SemidirectC4` ($C_4 \rtimes C_4$),
  `ModularMaximalCyclicGroup 2 1` ($M_{16}$), and `AlmostExtraspecialTwo 1` ($D_8 \circ C_4$)
  of order $16$ in $\mathcal{D}$ (`first_nonabelian_groups_in_classD`).
- **$p$-group $\Omega_{\{i\}}(G)$ criterion**: `IsDivisiblePowerGroup.natCard_orderDivPowSet_dvd`,
  `natCard_orderDivPowSet_dvd_of_subgroup_closure`, and
  `natCard_orderDivPowSet_dvd_of_top_ohm_eq`.

## Source correspondence

- `A_set_theoretic_version_of_equations_on_groups-REVISED2.tex`:
  - Section 2 (lines 119--123): Open problem 1 & remark ->
    `normalizerRootSumDivisibilityProperty`,
    `coset_divisibility_implies_normalizer_sum_divisible`.
  - Section 2 (lines 153--165): Theorem 2.6 -> `theorem2_6_ker_card`, `theorem2_6`,
    `exists_sylow_cyclic_decomposition_theorem2_6`, `finite_abelian_isDivisiblePowerGroup`.
  - Section 2 (lines 167--172): $D_8$ example, $A_G$, $\mathcal{D}$, and first non-abelian
    groups in $\mathcal{D}$ -> `admissiblePairs`, `dihedralFour_not_isDivisiblePowerGroup`,
    `not_isDivisiblePowerGroup_of_card_lt_sixteen`, `first_nonabelian_groups_in_classD`.
  - Section 2 (lines 174--180): $\Omega_{\{i\}}(G)$ divisibility ->
    `IsDivisiblePowerGroup.natCard_orderDivPowSet_dvd`,
    `natCard_orderDivPowSet_dvd_of_subgroup_closure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27026

/-! ### 1. Open Problem 1 and the Coset-Divisibility Remark -/

section OpenProblem1

/-- **Open Problem 1 property** for a finite group $G$: for every $n > 0$ and every non-normal
subgroup $L \le G$, $\gcd(n, |N_G(L)|)$ divides $\sum_{l \in L} |N_{n, l}|$. -/
def normalizerRootSumDivisibilityProperty (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ (n : ℕ) (L : Subgroup G), 0 < n → ¬ L.Normal →
    let _ := Fintype.ofFinite L
    Nat.gcd n (Nat.card (Subgroup.normalizer (L : Set G))) ∣
      ∑ l : L, Nat.card (Monoid.powEqSet n (l : G))

/-- Definitional expansion of `normalizerRootSumDivisibilityProperty`. -/
theorem normalizerRootSumDivisibilityProperty_def (G : Type*) [Group G] [Finite G] :
    normalizerRootSumDivisibilityProperty G =
      (∀ (n : ℕ) (L : Subgroup G), 0 < n → ¬ L.Normal →
        let _ := Fintype.ofFinite L
        Nat.gcd n (Nat.card (Subgroup.normalizer (L : Set G))) ∣
          ∑ l : L, Nat.card (Monoid.powEqSet n (l : G))) := by rfl

/-- Equivalent formulation of `normalizerRootSumDivisibilityProperty` in terms of
$|\{x \in G \mid x^n \in L\}|$. -/
theorem normalizerRootSumDivisibilityProperty_iff_pow_mem (G : Type*) [Group G] [Finite G] :
    normalizerRootSumDivisibilityProperty G ↔
      ∀ (n : ℕ) (L : Subgroup G), 0 < n → ¬ L.Normal →
        Nat.gcd n (Nat.card (Subgroup.normalizer (L : Set G))) ∣
          Nat.card {x : G | x ^ n ∈ L} := by
  classical
  rw [normalizerRootSumDivisibilityProperty_def]
  refine ⟨fun h n L hn hL ↦ ?_, fun h n L hn hL ↦ ?_⟩
  · have h' := h n L hn hL
    dsimp only at h'
    let _ := Fintype.ofFinite L
    rw [← Group.sum_natCard_powEqSet_subgroup L n]; convert h'
  · dsimp only
    let _ := Fintype.ofFinite L
    rw [Group.sum_natCard_powEqSet_subgroup L n]; exact h n L hn hL

/-- If every left coset $g N_G(L)$ has $\gcd(n, |N_G(L)|)$ dividing
$|\{x \in g N_G(L) \mid x^n \in L\}|$, then $\gcd(n, |N_G(L)|)$ divides
$\sum_{l \in L} |N_{n, l}|$. -/
theorem coset_divisibility_implies_normalizer_sum_divisible {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) [Fintype L] (n : ℕ)
    (hcoset : ∀ g : G, Nat.gcd n (Nat.card (Subgroup.normalizer (L : Set G))) ∣
      Nat.card {x : G | (∃ h ∈ Subgroup.normalizer (L : Set G), x = g * h) ∧ x ^ n ∈ L}) :
    Nat.gcd n (Nat.card (Subgroup.normalizer (L : Set G))) ∣
      ∑ l : L, Nat.card (Monoid.powEqSet n (l : G)) := by
  classical
  let N := Subgroup.normalizer (L : Set G); let _ := Fintype.ofFinite (G ⧸ N)
  let e : {x : G | x ^ n ∈ L} ≃
      Σ q : G ⧸ N, {x : G | (∃ h ∈ N, x = q.out * h) ∧ x ^ n ∈ L} :=
    { toFun := fun x ↦
        let q : G ⧸ N := QuotientGroup.mk x.1
        ⟨q, ⟨x.1, ⟨q.out⁻¹ * x.1, QuotientGroup.eq.mp (QuotientGroup.out_eq' q),
          (mul_inv_cancel_left q.out x.1).symm⟩, x.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨q, ⟨_, ⟨h, hh, rfl⟩, _⟩⟩ ↦ by
        have hmk : (QuotientGroup.mk (q.out * h) : G ⧸ N) = q :=
          ((QuotientGroup.eq).mpr (by
            simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
              Subgroup.inv_mem_iff] using hh)).trans (QuotientGroup.out_eq' q)
        exact Sigma.ext hmk
          (by dsimp only; exact (Subtype.heq_iff_coe_eq fun _ ↦ by rw [hmk]).mpr rfl) }
  rw [Group.sum_natCard_powEqSet_subgroup L n, Nat.card_congr e, Nat.card_sigma]
  exact Finset.dvd_sum fun q _ ↦ hcoset q.out

end OpenProblem1

/-! ### 2. Theorem 2.6: Finite Abelian Groups and Class $\mathcal{D}$ -/

section FiniteAbelian

private lemma pow_sub_one_dvd_self_and_card_nonemptySubsets {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (k : ℕ) :
    (2 ^ Nat.card H - 1) ^ k ∣ Nat.card (nonemptySubsets G) ^ k := by
  rw [natCard_nonemptySubsets]
  exact pow_dvd_pow_of_dvd
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (Subgroup.card_subgroup_dvd_card H)) k

private def zmodNsmulZeroEquivFinGcd (n m : ℕ) (hm : 0 < m) :
    {x : ZMod m // n • x = 0} ≃ Fin (Nat.gcd n m) := by
  have _ : NeZero m := ⟨hm.ne'⟩; let d := Nat.gcd n m; let m' := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hm
  have hdm : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hd_pos
  have hcop : Nat.Coprime (n / d) m' := Nat.coprime_div_gcd_div_gcd hd_pos
  refine
    { toFun := fun x ↦ ⟨x.1.val / m', Nat.div_lt_of_lt_mul
        (mul_comm m' d ▸ hdm.symm ▸ ZMod.val_lt x.1)⟩
      invFun := fun q ↦ ⟨((q.1 * m' : ℕ) : ZMod m), by
        rw [nsmul_eq_mul, ← Nat.cast_mul]; refine (ZMod.natCast_eq_zero_iff _ _).mpr ?_
        obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left n m
        have hcalc : n * (q.1 * m') = m * (n' * q.1) := calc
          n * (q.1 * m') = (d * n') * (q.1 * m') := congrArg (· * (q.1 * m')) hn'
          _ = (d * m') * (n' * q.1) := by ring
          _ = m * (n' * q.1) := by rw [hdm]
        exact ⟨n' * q.1, hcalc⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hx0 : ((n * x.1.val : ℕ) : ZMod m) = 0 := by
          simpa only [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using x.2
        have h1 : d * m' ∣ d * ((n / d) * x.1.val) := by
          rw [hdm, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)]
          exact (ZMod.natCast_eq_zero_iff _ _).mp hx0
        have hmul : x.1.val / m' * m' = x.1.val := Nat.div_mul_cancel
          (hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd_pos h1))
        dsimp only; rw [hmul, ZMod.natCast_zmod_val]
      right_inv := fun q ↦ Fin.ext <| by
        change ((q.1 * m' : ℕ) : ZMod m).val / m' = q.1
        rw [ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right q.2 hm'_pos).trans_eq hdm),
          Nat.mul_div_cancel _ hm'_pos] }

private lemma natCard_zmod_nsmul_eq_zero (n m : ℕ) (hm : 0 < m) :
    Nat.card {x : ZMod m // n • x = 0} = Nat.gcd n m := by
  rw [Nat.card_congr (zmodNsmulZeroEquivFinGcd n m hm),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Kernel cardinality for the $n$-th power endomorphism on a finite abelian group decomposed into
cyclic prime-power components. -/
theorem theorem2_6_ker_card {G ι : Type*} [CommGroup G] [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (v : ι → ℕ) (α : ∀ i, Fin (v i) → ℕ)
    (e : G ≃* (∀ i, Multiplicative (∀ j : Fin (v i), ZMod (p i ^ α i j))))
    {n : ℕ} (f : G →* G) (hf : ∀ x : G, f x = x ^ n) :
    Nat.card f.ker = ∏ i : ι, ∏ j : Fin (v i), Nat.gcd n (p i ^ α i j) := by
  let kerEquiv :
      f.ker ≃ ∀ i : ι, ∀ j : Fin (v i), {y : ZMod (p i ^ α i j) // n • y = 0} :=
    { toFun := fun x i j ↦ ⟨Multiplicative.toAdd (e x.1 i) j, by
        have hepow : (e x.1) ^ n = 1 := by rw [← map_pow, ← hf, x.2, map_one]
        simpa only [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, Pi.zero_apply,
          Pi.smul_apply] using congrFun (congrArg Multiplicative.toAdd (congrFun hepow i)) j⟩
      invFun := fun y ↦ ⟨e.symm (fun i ↦ Multiplicative.ofAdd fun j ↦ (y i j).1), by
        rw [MonoidHom.mem_ker, hf]; apply e.injective; rw [map_pow, e.apply_symm_apply, map_one]
        ext i j; simpa only [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_ofAdd, toAdd_one,
          Pi.zero_apply, Pi.smul_apply] using (y i j).2⟩
      left_inv := fun x ↦ Subtype.ext <| by apply e.injective; rw [e.apply_symm_apply]; rfl
      right_inv := fun y ↦ by ext i j; simp only [e.apply_symm_apply, toAdd_ofAdd] }
  rw [Nat.card_congr kerEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.card_pi]; exact Finset.prod_congr rfl fun j _ ↦
    natCard_zmod_nsmul_eq_zero n (p i ^ α i j) (pow_pos (Fact.out : (p i).Prime).pos _)

/-- **Theorem 2.6** (explicit Sylow-cyclic decomposition form): if $G$ is a finite abelian group
isomorphic to $\prod_i \prod_{j=1}^{v_i} C_{p_i^{\alpha_{ij}}}$, $n > 0$, and
$L \in \mathcal{P}^*(G)$, then
$|N_{n, L}| \in \{0, (2^{\prod_{i,j} \gcd(n, p_i^{\alpha_{ij}})} - 1)^{|L|}\}$,
and $|N_{n, L}| \mid |\mathcal{P}^*(G)|^{|L|}$ whenever $|N_{n, L}| \ne 0$. -/
theorem theorem2_6 {G ι : Type*} [CommGroup G] [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (v : ι → ℕ) (α : ∀ i, Fin (v i) → ℕ)
    (e : G ≃* (∀ i, Multiplicative (∀ j : Fin (v i), ZMod (p i ^ α i j))))
    {n : ℕ} (_ : 0 < n) {L : Set G} (hL : L.Nonempty) :
    (Nat.card (setPowSol n L) = 0 ∨
      Nat.card (setPowSol n L) =
        (2 ^ (∏ i : ι, ∏ j : Fin (v i), Nat.gcd n (p i ^ α i j)) - 1) ^ Nat.card L) ∧
    (Nat.card (setPowSol n L) ≠ 0 →
      Nat.card (setPowSol n L) ∣ Nat.card (nonemptySubsets G) ^ Nat.card L) := by
  have _ : Finite G := Finite.of_equiv _ e.symm.toEquiv
  let f : G →* G := powMonoidHom n
  have hf : ∀ x : G, f x = x ^ n := fun _ ↦ rfl
  have h21 := lemma2_1_iv f hf hL
  by_cases hsub : L ⊆ Set.range f
  · refine ⟨Or.inr ?_, fun _ ↦ ?_⟩
    · rw [h21.2 hsub, theorem2_6_ker_card p v α e f hf]
    · rw [h21.2 hsub]; exact pow_sub_one_dvd_self_and_card_nonemptySubsets f.ker (Nat.card L)
  · have hzero : Nat.card (setPowSol n L) = 0 := (h21.1 hsub).2
    exact ⟨Or.inl hzero, fun hne ↦ absurd hzero hne⟩

private def zmodAddEquivOfEq {m n : ℕ} (h : m = n) : ZMod m ≃+ ZMod n :=
  h ▸ AddEquiv.refl (ZMod m)

private lemma sylow_prime_pow_decomposition {G : Type*} [CommGroup G] [Finite G]
    (q : (Nat.card G).primeFactors) :
    let _ : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    ∃ (v : ℕ) (α : Fin v → ℕ), 1 ≤ v ∧ (∀ j, 1 ≤ α j) ∧
      Nonempty ((default : Sylow q.1 G).toSubgroup ≃*
        Multiplicative (∀ j : Fin v, ZMod (q.1 ^ α j))) := by
  have hq_prime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
  have _ : Fact q.1.Prime := ⟨hq_prime⟩; let P : Sylow q.1 G := default
  have hP_card : Nat.card P.toSubgroup = q.1 ^ (Nat.card G).factorization q.1 :=
    Sylow.card_eq_multiplicity P
  have hfac_pos : 0 < (Nat.card G).factorization q.1 := Nat.Prime.factorization_pos_of_dvd
    hq_prime Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors q.2)
  have hP_one_lt : 1 < Nat.card P.toSubgroup := hP_card ▸ one_lt_pow₀ hq_prime.one_lt hfac_pos.ne'
  obtain ⟨κ, r, e, hκ_fin, hr_prime, he_pos, ⟨iso⟩⟩ :=
    AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv (Additive P.toSubgroup)
  let _ := Fintype.ofFinite κ
  have hcard_prod : Nat.card P.toSubgroup = ∏ k : κ, r k ^ e k := by
    rw [Nat.card_congr Additive.ofMul, Nat.card_congr iso.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have _ : NeZero (r k ^ e k) := ⟨pow_ne_zero _ (hr_prime k).ne_zero⟩
    exact Nat.card_zmod (r k ^ e k)
  have hr_eq : ∀ k : κ, r k = q.1 := fun k ↦ by
    have hdvd3 : r k ∣ q.1 ^ (Nat.card G).factorization q.1 := by
      rw [← hP_card, hcard_prod]
      exact (dvd_pow_self (r k) (he_pos k).ne').trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    exact (Nat.prime_dvd_prime_iff_eq (hr_prime k) hq_prime).mp
      ((hr_prime k).dvd_of_dvd_pow hdvd3)
  have hκ_ne : Nonempty κ := by
    by_contra hκ_emp; rw [not_nonempty_iff] at hκ_emp
    have hprod1 : (∏ k : κ, r k ^ e k) = 1 := by simp
    rw [hprod1] at hcard_prod; omega
  let v := Nat.card κ; let ek : κ ≃ Fin v := Finite.equivFin κ; let α := fun j ↦ e (ek.symm j)
  let iso1 : (∀ k : κ, ZMod (r k ^ e k)) ≃+ (∀ k : κ, ZMod (q.1 ^ e k)) :=
    AddEquiv.piCongrRight fun k ↦ zmodAddEquivOfEq (congrArg (· ^ e k) (hr_eq k))
  have auxL : ∀ {k₁ k₂ : κ} (h : k₁ = k₂) (f : ∀ k, ZMod (q.1 ^ e k)),
      (congrArg (fun k' ↦ ZMod (q.1 ^ e k')) h).mp (f k₁) = f k₂ := by intro _ _ rfl _; rfl
  have auxR : ∀ {j₁ j₂ : Fin v} (h : j₁ = j₂) (g : ∀ j, ZMod (q.1 ^ α j)),
      (congrArg (fun k' ↦ ZMod (q.1 ^ e k')) (congrArg ek.symm h)).mp (g j₁) = g j₂ := by
    intro _ _ rfl _; rfl
  let iso2 : (∀ k : κ, ZMod (q.1 ^ e k)) ≃+ (∀ j : Fin v, ZMod (q.1 ^ α j)) :=
    { toFun := fun f j ↦ f (ek.symm j)
      invFun := fun g k ↦
        (congrArg (fun k' ↦ ZMod (q.1 ^ e k')) (ek.symm_apply_apply k)).mp (g (ek k))
      left_inv := fun f ↦ funext fun k ↦ auxL (ek.symm_apply_apply k) f
      right_inv := fun g ↦ funext fun j ↦ auxR (ek.apply_symm_apply j) g
      map_add' := fun _ _ ↦ rfl }
  exact ⟨v, α, Nat.card_pos, fun j ↦ he_pos (ek.symm j),
    ⟨AddEquiv.toMultiplicativeRight ((iso.trans iso1).trans iso2)⟩⟩

/-- **Theorem 2.6** (existence of Sylow-cyclic decomposition for every nontrivial finite
abelian group): there exist $k = |\iota| \ge 1$ distinct primes $p_i$, positive cyclic factor
counts $v_i \ge 1$, positive exponents $\alpha_{ij} \ge 1$, and an isomorphism
$G \simeq \prod_i \prod_{j=1}^{v_i} C_{p_i^{\alpha_{ij}}}$ yielding the Theorem 2.6 cardinality
formula and divisibility for every $n > 0$ and $L \in \mathcal{P}^*(G)$. -/
theorem exists_sylow_cyclic_decomposition_theorem2_6 {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, Fact (p i).Prime)
      (v : ι → ℕ) (α : ∀ i, Fin (v i) → ℕ),
      Nonempty ι ∧ Function.Injective p ∧ (∀ i, 1 ≤ v i) ∧ (∀ i j, 1 ≤ α i j) ∧
        Nonempty (G ≃* (∀ i, Multiplicative (∀ j : Fin (v i), ZMod (p i ^ α i j)))) ∧
        ∀ (n : ℕ) (L : Set G), 0 < n → L.Nonempty →
          (Nat.card (setPowSol n L) = 0 ∨
            Nat.card (setPowSol n L) =
              (2 ^ (∏ i : ι, ∏ j : Fin (v i), Nat.gcd n (p i ^ α i j)) - 1) ^ Nat.card L) ∧
          (Nat.card (setPowSol n L) ≠ 0 →
            Nat.card (setPowSol n L) ∣ Nat.card (nonemptySubsets G) ^ Nat.card L) := by
  let ι := (Nat.card G).primeFactors
  have hne : Nonempty ι := (Nat.nonempty_primeFactors.mpr Finite.one_lt_card).to_subtype
  let p : ι → ℕ := Subtype.val
  have hp_inst : ∀ i : ι, Fact (p i).Prime := fun i ↦ ⟨Nat.prime_of_mem_primeFactors i.2⟩
  have hdata : ∀ i : ι, _ := fun i ↦ sylow_prime_pow_decomposition i
  let v : ι → ℕ := fun i ↦ (hdata i).choose
  let α : ∀ i : ι, Fin (v i) → ℕ := fun i ↦ (hdata i).choose_spec.choose
  have hn : ∀ {q : ℕ} [Fact q.Prime] (P : Sylow q G), P.Normal := fun P ↦ inferInstance
  have huniq : ∀ i : ι, Unique (Sylow (p i) G) :=
    fun i ↦ Sylow.unique_of_normal (default : Sylow (p i) G) (hn default)
  let e_pi : (∀ i : ι, ∀ P : Sylow (p i) G, P) ≃*
      (∀ i : ι, (default : Sylow (p i) G).toSubgroup) :=
    MulEquiv.piCongrRight fun i ↦
      { toFun := fun f ↦ f default
        invFun := fun x P ↦ ⟨(x : G), (Subsingleton.elim P default) ▸ x.2⟩
        left_inv := fun f ↦ funext fun P ↦ by rcases Subsingleton.elim P default with rfl; rfl
        right_inv := fun _ ↦ Subtype.ext rfl, map_mul' := fun _ _ ↦ rfl }
  let e : G ≃* (∀ i : ι, Multiplicative (∀ j : Fin (v i), ZMod (p i ^ α i j))) :=
    ((Sylow.directProductOfNormal hn).symm.trans e_pi).trans
      (MulEquiv.piCongrRight fun i ↦ Classical.choice (hdata i).choose_spec.choose_spec.2.2)
  exact ⟨ι, inferInstance, p, hp_inst, v, α, hne, Subtype.val_injective,
    fun i ↦ (hdata i).choose_spec.choose_spec.1,
    fun i j ↦ (hdata i).choose_spec.choose_spec.2.1 j,
    ⟨e⟩, fun _ _ hn_pos hL ↦ theorem2_6 p v α e hn_pos hL⟩

/-- Every finite abelian group belongs to $\mathcal{D}$. -/
theorem finite_abelian_isDivisiblePowerGroup (G : Type*) [CommGroup G] [Finite G] :
    IsDivisiblePowerGroup G := by
  rw [isDivisiblePowerGroup_iff]; intro n L _ hL hne
  let f : G →* G := powMonoidHom n
  have hf : ∀ x : G, f x = x ^ n := fun _ ↦ rfl
  have h21 := lemma2_1_iv f hf hL
  have hsub : L ⊆ Set.range f := by
    by_contra hnot; obtain ⟨S, hS⟩ := hne
    have hmt : setPowSol n L = ∅ := (h21.1 hnot).1; rw [hmt] at hS; exact hS
  rw [h21.2 hsub]; exact pow_sub_one_dvd_self_and_card_nonemptySubsets f.ker (Nat.card L)

end FiniteAbelian

/-! ### 3. Open Problem 2 ($A_G$, Class $\mathcal{D}$) and the $D_8$ Counterexample -/

section ClassDOpenProblem2

/-- The admissible parameter set
$A_G = \{(n, L) \in \mathbb{N}^* \times \mathcal{P}^*(G) \mid |N_{n, L}| \ne 0\}$ for a group $G$.
-/
def admissiblePairs (G : Type*) [Group G] : Set (ℕ × Set G) :=
  {p | 0 < p.1 ∧ p.2.Nonempty ∧ Nat.card (setPowSol p.1 p.2) ≠ 0}

/-- Definitional expansion of `admissiblePairs`. -/
theorem admissiblePairs_def (G : Type*) [Group G] :
    admissiblePairs G = {p | 0 < p.1 ∧ p.2.Nonempty ∧ Nat.card (setPowSol p.1 p.2) ≠ 0} := by
  rfl

/-- Membership characterization for `admissiblePairs`. -/
@[simp, grind =]
theorem mem_admissiblePairs_iff {G : Type*} [Group G] {p : ℕ × Set G} :
    p ∈ admissiblePairs G ↔ 0 < p.1 ∧ p.2.Nonempty ∧ Nat.card (setPowSol p.1 p.2) ≠ 0 := by
  rfl

/-- Characterization of the class $\mathcal{D}$ via $A_G$: a finite group $G$ lies in
$\mathcal{D}$ if and only if $|N_{n, L}| \mid |\mathcal{P}^*(G)|^{|L|}$ for all
$(n, L) \in A_G$. -/
theorem isDivisiblePowerGroup_iff_admissiblePairs (G : Type*) [Group G] [Finite G] :
    IsDivisiblePowerGroup G ↔
      ∀ p ∈ admissiblePairs G,
        Nat.card (setPowSol p.1 p.2) ∣ Nat.card (nonemptySubsets G) ^ Nat.card p.2 := by
  rw [isDivisiblePowerGroup_iff_natCard_ne_zero]
  exact ⟨fun h ⟨n, L⟩ ⟨hn, hL, hne⟩ ↦ h n L hn hL hne,
    fun h n L hn hL hne ↦ h (n, L) ⟨hn, hL, hne⟩⟩

/-- Counterexample on $D_8 = \mathrm{DihedralGroup}\ 4$ showing non-abelian groups need not lie in
$\mathcal{D}$: for $n = 2$ and $L = \{1\}$, $|N_{2, \{1\}}| = 63$,
$|\mathcal{P}^*(D_8)|^{|\{1\}|} = 255$, $63 \nmid 255$, and $D_8 \notin \mathcal{D}$. -/
theorem dihedralFour_not_isDivisiblePowerGroup :
    Nat.card (setPowSol 2 ({1} : Set (DihedralGroup 4))) = 63 ∧
      Nat.card (nonemptySubsets (DihedralGroup 4)) ^ Nat.card ({1} : Set (DihedralGroup 4)) =
        255 ∧ ¬ (63 ∣ 255) ∧ ¬ IsDivisiblePowerGroup (DihedralGroup 4) := by
  have hpow : Nat.card (Monoid.powEqSet 2 (1 : DihedralGroup 4)) = 6 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Monoid.mem_powEqSet_iff),
      Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hsol : Nat.card (setPowSol 2 ({1} : Set (DihedralGroup 4))) = 63 := by
    rw [natCard_setPowSol_singleton, hpow]; decide
  have hsub :
      Nat.card (nonemptySubsets (DihedralGroup 4)) ^ Nat.card ({1} : Set (DihedralGroup 4)) =
        255 := by
    rw [natCard_nonemptySubsets, Nat.card_eq_fintype_card, DihedralGroup.card,
      Nat.card_coe_set_eq, Set.ncard_singleton]; decide
  refine ⟨hsol, hsub, by decide, fun hD ↦ (by decide : ¬ (63 ∣ 255)) ?_⟩
  have hdiv := (isDivisiblePowerGroup_iff_natCard_ne_zero (DihedralGroup 4)).mp hD 2 {1}
    (by omega) ⟨1, rfl⟩ (by rw [hsol]; omega)
  rwa [hsol, hsub] at hdiv

end ClassDOpenProblem2

/-! ### 4. Smallest Non-Abelian Groups in $\mathcal{D}$ -/

section SmallNonAbelianAndOrderSixteen

private lemma two_pow_sub_one_dvd_iff {a b : ℕ} : 2 ^ a - 1 ∣ 2 ^ b - 1 ↔ a ∣ b := by
  refine ⟨fun hdvd ↦ ?_, fun h ↦ Nat.pow_sub_one_dvd_pow_sub_one 2 h⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [pow_zero, tsub_self, zero_dvd_iff] at hdvd
    rcases eq_or_ne b 0 with rfl | hbne; · simp
    have : 1 < 2 ^ b := Nat.one_lt_pow hbne (by omega); omega
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    set q := b / a; set r := b % a
    have h1 : 1 ≤ 2 ^ (a * q) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by omega)
    have hdecomp : 2 ^ b - 1 = (2 ^ (a * q) - 1) * 2 ^ r + (2 ^ r - 1) := by
      calc 2 ^ b - 1 = 2 ^ (a * q) * 2 ^ r - 1 := by rw [← pow_add, Nat.div_add_mod]
        _ = (2 ^ (a * q) - 1 + 1) * 2 ^ r - 1 := by rw [Nat.sub_add_cancel h1]
        _ = (2 ^ (a * q) - 1) * 2 ^ r + (2 ^ r - 1) := by rw [add_mul, one_mul]; omega
    have hdvd_r : 2 ^ a - 1 ∣ 2 ^ r - 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left
      (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right a q)) _)).mp (hdecomp ▸ hdvd)
    have hpow_lt : 2 ^ r < 2 ^ a := Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.mod_lt b ha_pos)
    have hr_zero : 2 ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r (by omega)
    rcases eq_or_ne r 0 with hr0 | hrne; · exact Nat.dvd_of_mod_eq_zero hr0
    have : 1 < 2 ^ r := Nat.one_lt_pow hrne (by omega); omega

private lemma not_isDivisiblePowerGroup_of_powEqSet_not_dvd {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hn : 0 < n) (l : G) (hpos : 0 < Nat.card (Monoid.powEqSet n l))
    (hndvd : ¬ Nat.card (Monoid.powEqSet n l) ∣ Nat.card G) : ¬ IsDivisiblePowerGroup G := by
  intro hD
  have hdiv := (isDivisiblePowerGroup_iff_natCard_ne_zero G).mp hD n {l} hn ⟨l, rfl⟩ <| by
    rw [natCard_setPowSol_singleton]
    have : 2 ≤ 2 ^ Nat.card (Monoid.powEqSet n l) := Nat.one_lt_pow hpos.ne' (by omega); omega
  have hL : Nat.card ({l} : Set G) = 1 := by rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [natCard_setPowSol_singleton, hL, pow_one, natCard_nonemptySubsets] at hdiv
  exact hndvd (two_pow_sub_one_dvd_iff.mp hdiv)

private lemma isMulCommutative_of_prime_card {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p) : IsMulCommutative G := by
  have _ : Fact p.Prime := ⟨hp⟩; have _ : IsCyclic G := isCyclic_of_prime_card hcard
  let _ : CommGroup G := IsCyclic.commGroup; exact isMulCommutative_iff.mpr fun _ _ ↦ mul_comm _ _

private lemma isMulCommutative_of_prime_sq_card {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ 2) : IsMulCommutative G :=
  have _ : Fact p.Prime := ⟨hp⟩; IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard

private lemma isMulCommutative_of_orderOf_eq_card {G : Type*} [Group G] [Finite G]
    (x : G) (hord : orderOf x = Nat.card G) : IsMulCommutative G := by
  have _ : IsCyclic G := isCyclic_of_orderOf_eq_card x hord
  let _ : CommGroup G := IsCyclic.commGroup; exact isMulCommutative_iff.mpr fun _ _ ↦ mul_comm _ _

private lemma pow_natCard_subgroup_eq_one {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (x : G) (hx : x ∈ H) : x ^ Nat.card H = 1 := by
  classical
  let _ := Fintype.ofFinite H
  simpa only [Subgroup.coe_pow, OneMemClass.coe_one, Nat.card_eq_fintype_card] using
    congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hx⟩ : H)))

private lemma sylow_card_prime_pow_one {G : Type*} [Group G] [Finite G] {p a : ℕ}
    [Fact p.Prime] (ha : a ≠ 0) (hna : ¬ p ∣ a) (hcard : Nat.card G = a * p)
    (P : Sylow p G) : Nat.card P.toSubgroup = p := by
  have hp : p.Prime := Fact.out
  have hm : (a * p).factorization p = 1 := by
    rw [Nat.factorization_mul ha hp.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hna, zero_add, hp.factorization_self]
  rw [Sylow.card_eq_multiplicity P, hcard, hm, pow_one]

private lemma sylow_normal_of_card_eq_one {G : Type*} [Group G] {p : ℕ}
    (hsy : Nat.card (Sylow p G) = 1) (P : Sylow p G) : P.toSubgroup.Normal :=
  have _ : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hsy).1
  ⟨fun n hn g ↦ by rw [← Subsingleton.elim (g • P) P]; exact ⟨n, hn, rfl⟩⟩

private lemma exists_gen_of_prime_card_subgroup {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {p : ℕ} (hp : p.Prime) (hH : Nat.card H = p) :
    ∃ a : G, a ∈ H ∧ a ≠ 1 ∧ a ^ p = 1 ∧ orderOf a = p ∧ H = Subgroup.zpowers a := by
  have _ : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (hH ▸ hp.one_lt)
  obtain ⟨a, ha1⟩ := exists_ne (1 : H)
  have ha1' : a.1 ≠ 1 := fun h ↦ ha1 (Subtype.ext h)
  have hap : a.1 ^ p = 1 := hH ▸ pow_natCard_subgroup_eq_one H a.1 a.2
  have hord : orderOf a.1 = p := ((Nat.dvd_prime hp).mp
    (orderOf_dvd_of_pow_eq_one hap)).resolve_left (mt orderOf_eq_one_iff.mp ha1')
  exact ⟨a.1, a.2, ha1', hap, hord, (Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr a.2) (by rw [Nat.card_zpowers, hord, hH])).symm⟩

private lemma pow_two_mem_of_index_two {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hidx : H.index = 2) (x : G) : x ^ 2 ∈ H := by
  have _ : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hqcard : Nat.card (G ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hidx]
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  rw [← QuotientGroup.eq_one_iff (x ^ 2), QuotientGroup.mk_pow, ← hqcard,
    Nat.card_eq_fintype_card]; exact pow_card_eq_one

private lemma zpowers_mem_pow_lt {G : Type*} [Group G] {a : G} {k : ℕ} (hk : 0 < k)
    (hak : a ^ k = 1) {x : G} (hx : x ∈ Subgroup.zpowers a) : ∃ i < k, x = a ^ i := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hnn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hk.ne')
  have hlt : m % (k : ℤ) < k := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hk)
  refine ⟨(m % k).toNat, by omega, ?_⟩
  conv_lhs => rw [(Int.mul_ediv_add_emod m k).symm, zpow_add, zpow_mul, zpow_natCast, hak,
    one_zpow, one_mul]
  rw [← zpow_natCast, Int.ofNat_toNat, max_eq_left hnn]

private lemma natCard_compl_subgroup {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {x : G // x ∉ H} = Nat.card G - Nat.card H := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]

private lemma natCard_eq_two_add_compl_of_subgroup {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {S : Set G} {u v : G} (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v)
    (hS : ∀ x : G, x ∈ S ↔ (x = u ∨ x = v) ∨ x ∉ H) :
    Nat.card S = 2 + (Nat.card G - Nat.card H) := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ.filter fun x : G ↦ x ∈ S) =
      insert u (insert v (Finset.univ.filter fun x : G ↦ x ∉ H)) by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      simpa only [or_assoc] using hS x,
    Finset.card_insert_of_notMem (by simp [hu, huv]),
    Finset.card_insert_of_notMem (by simp [hv]),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_compl_subgroup]; omega

private lemma sup_eq_top_of_coprime_card {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) {a b : ℕ} (ha : Nat.card A = a) (hb : Nat.card B = b)
    (hcop : Nat.Coprime a b) (hcard : Nat.card G = a * b) : A ⊔ B = ⊤ :=
  Subgroup.eq_top_of_card_eq _ <| Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card (A ⊔ B))
    (hcard ▸ hcop.mul_dvd_of_dvd_of_dvd (ha ▸ Subgroup.card_dvd_of_le le_sup_left)
      (hb ▸ Subgroup.card_dvd_of_le le_sup_right))

private lemma isMulCommutative_of_union_comm_sup_eq_top {G : Type*} [Group G]
    (A B : Subgroup G) (hsup : A ⊔ B = ⊤)
    (hAA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hBB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) : IsMulCommutative G := by
  have hcl : Subgroup.closure ((A : Set G) ∪ B) = ⊤ := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, hsup]
  have hgen : ∀ u ∈ (A : Set G) ∪ B, ∀ v ∈ (A : Set G) ∪ B, u * v = v * u := by
    rintro u (hu | hu) v (hv | hv) <;>
      first | exact hAA u hu v hv | exact hAB u hu v hv |
        exact (hAB v hv u hu).symm | exact hBB u hu v hv
  have hZ : Subgroup.center G = ⊤ := by
    rw [eq_top_iff, ← hcl, Subgroup.closure_le]; intro u hu
    have htop : (⊤ : Subgroup G) ≤ Subgroup.centralizer {u} := by
      rw [← hcl, Subgroup.closure_le]; intro v hv
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hgen u hu v hv
    exact Subgroup.mem_center_iff.mpr fun g ↦ (htop (Subgroup.mem_top g) u rfl).symm
  exact isMulCommutative_iff.mpr fun x y ↦
    (Subgroup.mem_center_iff.mp (hZ ▸ Subgroup.mem_top x) y).symm

private lemma quotient_index_two_eq {G : Type*} [Group G] (H : Subgroup G)
    (hidx : H.index = 2) {b : G} (hb : b ∉ H) (y : G) : y ∈ H ∨ ∃ h ∈ H, y = b * h := by
  by_cases hy : y ∈ H; · exact Or.inl hy
  have hN : H.Normal := Subgroup.normal_of_index_eq_two hidx
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.mp hidx
  have hyb : y * b⁻¹ ∈ H := (show y * a * (b * a)⁻¹ = y * b⁻¹ by group) ▸
    H.mul_mem ((ha y).elim And.left fun h ↦ absurd h.1 hy)
      (H.inv_mem ((ha b).elim And.left fun h ↦ absurd h.1 hb))
  exact Or.inr ⟨b⁻¹ * y, hN.mem_comm hyb, (mul_inv_cancel_left b y).symm⟩

private lemma isMulCommutative_of_zpowers_index_two_comm {G : Type*} [Group G]
    {a b : G} (hidx : (Subgroup.zpowers a).index = 2) (hb : b ∉ Subgroup.zpowers a)
    (hcomm : Commute b a) : IsMulCommutative G := by
  have hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
    rw [eq_top_iff]; intro g _
    rcases quotient_index_two_eq (Subgroup.zpowers a) hidx hb g with hg | ⟨h, hh, rfl⟩
    · exact Subgroup.mem_sup_left hg
    · exact (Subgroup.zpowers a ⊔ Subgroup.zpowers b).mul_mem
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers b)) (Subgroup.mem_sup_left hh)
  refine isMulCommutative_of_union_comm_sup_eq_top _ _ hsup ?_ ?_ ?_
  · rintro _ ⟨m, rfl⟩ _ ⟨k, rfl⟩; exact (((Commute.refl a).zpow_left m).zpow_right k).eq
  · rintro _ ⟨m, rfl⟩ _ ⟨k, rfl⟩; exact (((Commute.refl b).zpow_left m).zpow_right k).eq
  · rintro _ ⟨m, rfl⟩ _ ⟨k, rfl⟩; exact ((hcomm.symm.zpow_left m).zpow_right k).eq

private lemma not_isDivisiblePowerGroup_of_card_two_mul_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (h2p : 2 < p) (hcard : Nat.card G = 2 * p)
    (hnc : ¬ IsMulCommutative G) : ¬ IsDivisiblePowerGroup G := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; let P : Sylow p G := default
  have h2ndvd : ¬ p ∣ 2 := fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega
  have hP_card : Nat.card P.toSubgroup = p := sylow_card_prime_pow_one (by omega) h2ndvd hcard P
  have hP_idx : P.toSubgroup.index = 2 := Nat.eq_of_mul_eq_mul_left hp.pos
    (by have hmul := P.toSubgroup.card_mul_index; rwa [hP_card, hcard, mul_comm 2 p] at hmul)
  have _ : P.toSubgroup.Normal := Subgroup.normal_of_index_eq_two hP_idx
  have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr h2ndvd).symm
  have hmem (x : G) : x ^ 2 = 1 ↔ x = 1 ∨ x ∉ P.toSubgroup := by
    refine ⟨fun hx2 ↦ ?_, ?_⟩
    · by_cases hxP : x ∈ P.toSubgroup
      · left; have hxp : x ^ p = 1 := hP_card ▸ pow_natCard_subgroup_eq_one P.toSubgroup x hxP
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd
          (orderOf_dvd_of_pow_eq_one hx2) (orderOf_dvd_of_pow_eq_one hxp)))
      · exact Or.inr hxP
    · rintro (rfl | hxP); · simp
      have hord_ndvd_p : ¬ (orderOf x ∣ p) := fun hdp ↦ by
        have hqcard : Nat.card (G ⧸ P.toSubgroup) = 2 := by rw [← Subgroup.index_eq_card, hP_idx]
        let _ := Fintype.ofFinite (G ⧸ P.toSubgroup)
        have hq2 : (QuotientGroup.mk x : G ⧸ P.toSubgroup) ^ 2 = 1 := by
          rw [← hqcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        have hqp : (QuotientGroup.mk x : G ⧸ P.toSubgroup) ^ p = 1 := by
          rw [← QuotientGroup.mk_pow, orderOf_dvd_iff_pow_eq_one.mp hdp, QuotientGroup.mk_one]
        exact hxP ((QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp
          (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hq2) (orderOf_dvd_of_pow_eq_one hqp)))))
      obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (hcard ▸ orderOf_dvd_natCard x)
      rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hp).mp hb with rfl | rfl
      · exact absurd (orderOf_eq_one_iff.mp (by simpa using hab.symm))
          fun (h1 : x = 1) ↦ hxP (h1 ▸ P.toSubgroup.one_mem)
      · exact absurd (dvd_of_eq (by simpa using hab.symm)) hord_ndvd_p
      · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (by simpa using hab.symm))
      · exact absurd (isMulCommutative_of_orderOf_eq_card x (by simpa [hcard] using hab.symm)) hnc
  have hpow_card : Nat.card (Monoid.powEqSet 2 (1 : G)) = 1 + p := by
    let _ := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun x : G ↦ x ∈ Monoid.powEqSet 2 (1 : G)) =
        insert 1 (Finset.univ.filter fun x : G ↦ x ∉ P.toSubgroup) by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Monoid.mem_powEqSet_iff]; exact hmem x,
      Finset.card_insert_of_notMem (by simp), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, natCard_compl_subgroup, hcard, hP_card]; omega
  have hndvd : ¬ (1 + p ∣ 2 * p) := by
    rintro ⟨k, hk⟩; rcases k with _ | _ | k
    · omega
    · omega
    · have := Nat.mul_le_mul_left (1 + p) (by omega : 2 ≤ k + 2); rw [← hk] at this; omega
  exact not_isDivisiblePowerGroup_of_powEqSet_not_dvd (n := 2) (by omega) 1
    (by rw [hpow_card]; omega) (by rw [hpow_card, hcard]; exact hndvd)

private lemma card_eight_orderOf_eq_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 8) (hnc : ¬ IsMulCommutative G) {x : G} (hx2 : x ^ 2 ≠ 1) :
    orderOf x = 4 := by
  have hord_dvd : orderOf x ∣ 2 ^ 3 := by
    rw [show 2 ^ 3 = 8 by decide, ← hcard]; exact orderOf_dvd_natCard x
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd with ⟨k, hk3, hord_eq⟩
  interval_cases k
  · exact absurd (orderOf_eq_one_iff.mp (by simpa using hord_eq)) fun h1 ↦ hx2 (by simp [h1])
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (by simpa using hord_eq))) hx2
  · simpa using hord_eq
  · exact absurd (isMulCommutative_of_orderOf_eq_card x (by rw [hord_eq, hcard]; decide)) hnc

private lemma not_isDivisiblePowerGroup_of_card_eight {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 8) (hnc : ¬ IsMulCommutative G) : ¬ IsDivisiblePowerGroup G := by
  have hex_a : ∃ a : G, a ^ 2 ≠ 1 := by
    by_contra h2; push Not at h2; apply hnc; refine isMulCommutative_iff.mpr fun x y ↦ ?_
    have hinv (g : G) : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by simpa only [sq] using h2 g)
    rw [← hinv (x * y), mul_inv_rev, hinv y, hinv x]
  obtain ⟨a, ha2⟩ := hex_a
  have hord4 : orderOf a = 4 := card_eight_orderOf_eq_four hcard hnc ha2
  have ha4 : a ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord4)
  have ha_ne_a3 : a ≠ a ^ 3 := fun h13 ↦ ha2 <| by
    simpa only [inv_mul_cancel, pow_succ' a 2, inv_mul_cancel_left] using
      (congrArg (a⁻¹ * ·) h13).symm
  let H : Subgroup G := Subgroup.zpowers a
  have hH_card : Nat.card H = 4 := by rw [Nat.card_zpowers, hord4]
  have hH_idx : H.index = 2 := by
    have hmul := H.card_mul_index; rw [hH_card, hcard] at hmul; omega
  have hN : H.Normal := Subgroup.normal_of_index_eq_two hH_idx
  have hH_cases : ∀ x ∈ H, x = 1 ∨ x = a ∨ x = a ^ 2 ∨ x = a ^ 3 := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := zpowers_mem_pow_lt (by omega : 0 < 4) ha4 hx; interval_cases i <;> simp
  have ha3_sq : (a ^ 3) ^ 2 = a ^ 2 := by
    rw [← pow_mul, show 3 * 2 = 4 + 2 by decide, pow_add, ha4, one_mul]
  by_cases hall : ∀ x : G, x ∉ H → x ^ 2 = 1
  · have hmem (x : G) : x ∈ Monoid.powEqSet 2 (1 : G) ↔ (x = 1 ∨ x = a ^ 2) ∨ x ∉ H := by
      rw [Monoid.mem_powEqSet_iff]; refine ⟨fun hx2 ↦ ?_, ?_⟩
      · by_cases hxH : x ∈ H
        · left; rcases hH_cases x hxH with rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, absurd hx2 ha2, Or.inr rfl, absurd (ha3_sq.symm.trans hx2) ha2]
        · exact Or.inr hxH
      · rintro ((rfl | rfl) | hxH)
        exacts [one_pow 2, by rw [← pow_mul, show 2 * 2 = 4 by decide, ha4], hall x hxH]
    have hpow_card : Nat.card (Monoid.powEqSet 2 (1 : G)) = 6 := by
      rw [natCard_eq_two_add_compl_of_subgroup H H.one_mem
        (Subgroup.pow_mem H (Subgroup.mem_zpowers a) 2) ha2.symm hmem, hcard, hH_card]
    exact not_isDivisiblePowerGroup_of_powEqSet_not_dvd (n := 2) (by omega) 1
      (by rw [hpow_card]; omega) (by rw [hpow_card, hcard]; decide)
  · push Not at hall; obtain ⟨b, hbH, hb2⟩ := hall
    have hb4 : (b ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 by decide]
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (card_eight_orderOf_eq_four hcard hnc hb2))
    have hb2_eq : b ^ 2 = a ^ 2 := by
      rcases hH_cases (b ^ 2) (pow_two_mem_of_index_two hH_idx b) with h1 | h2 | h3 | h4
      exacts [absurd h1 hb2, absurd (h2 ▸ hb4) ha2, h3, absurd (ha3_sq ▸ h4 ▸ hb4) ha2]
    have hconj_sq : (b * a * b⁻¹) ^ 2 ≠ 1 := fun hsq ↦ ha2 <| by
      have heq : b * a ^ 2 * b⁻¹ = 1 :=
        (by simp only [sq, mul_assoc, inv_mul_cancel_left] :
          b * a ^ 2 * b⁻¹ = (b * a * b⁻¹) ^ 2).trans hsq
      simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
        congrArg (fun z ↦ b⁻¹ * z * b) heq
    have hconj_eq : b * a * b⁻¹ = a⁻¹ := by
      have ha_inv : a ^ 3 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha4])
      rcases hH_cases (b * a * b⁻¹) (hN.conj_mem a (Subgroup.mem_zpowers a) b) with
        h1 | h2 | h3 | h4
      · exact absurd (by simp [h1]) hconj_sq
      · exfalso; refine hnc (isMulCommutative_of_zpowers_index_two_comm hH_idx hbH ?_)
        change b * a = a * b
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * b) h2
      · rw [h3, ← pow_mul, ha4] at hconj_sq; exact absurd rfl hconj_sq
      · exact h4.trans ha_inv
    have hpow_outside (y : G) (hyH : y ∉ H) : y ^ 2 = a ^ 2 := by
      rcases quotient_index_two_eq H hH_idx hbH y with hy | ⟨h, hh, rfl⟩
      · exact absurd hy hyH
      · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        have hconj_m : b * a ^ m * b⁻¹ = (a ^ m)⁻¹ := by
          simpa [MulAut.conj_apply, hconj_eq, inv_zpow] using map_zpow (MulAut.conj b) a m
        calc (b * a ^ m) ^ 2 = (b * a ^ m * b⁻¹) * b ^ 2 * a ^ m := by rw [sq]; group
          _ = (a ^ m)⁻¹ * (a ^ m * a ^ 2) := by
            rw [hconj_m, hb2_eq, mul_assoc, (((Commute.refl a).pow_left 2).zpow_right m).eq]
          _ = a ^ 2 := inv_mul_cancel_left _ _
    have hmem (x : G) : x ∈ Monoid.powEqSet 2 (a ^ 2) ↔ (x = a ∨ x = a ^ 3) ∨ x ∉ H := by
      rw [Monoid.mem_powEqSet_iff]; refine ⟨fun hx2 ↦ ?_, ?_⟩
      · by_cases hxH : x ∈ H
        · left; rcases hH_cases x hxH with rfl | rfl | rfl | rfl
          · exact absurd (by simpa using hx2.symm) ha2
          · exact Or.inl rfl
          · rw [← pow_mul, ha4] at hx2; exact absurd hx2.symm ha2
          · exact Or.inr rfl
        · exact Or.inr hxH
      · rintro ((rfl | rfl) | hxH); exacts [rfl, ha3_sq, hpow_outside x hxH]
    have hpow_card : Nat.card (Monoid.powEqSet 2 (a ^ 2)) = 6 := by
      rw [natCard_eq_two_add_compl_of_subgroup H (Subgroup.mem_zpowers a)
        (Subgroup.pow_mem H (Subgroup.mem_zpowers a) 3) ha_ne_a3 hmem, hcard, hH_card]
    exact not_isDivisiblePowerGroup_of_powEqSet_not_dvd (n := 2) (by omega) (a ^ 2)
      (by rw [hpow_card]; omega) (by rw [hpow_card, hcard]; decide)

private lemma exists_sylow_of_orderOf_eq {G : Type*} [Group G] {p : ℕ}
    {x : G} (hx : orderOf x = p) : ∃ P : Sylow p G, x ∈ P.toSubgroup :=
  let ⟨P, hP⟩ := (IsPGroup.of_card (n := 1)
    (by rw [pow_one, Nat.card_zpowers, hx]) : IsPGroup p (Subgroup.zpowers x)).exists_le_sylow
  ⟨P, hP (Subgroup.mem_zpowers x)⟩

private lemma not_isDivisiblePowerGroup_of_card_twelve {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 12) (hnc : ¬ IsMulCommutative G) : ¬ IsDivisiblePowerGroup G := by
  classical
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hP_card (P : Sylow 3 G) : Nat.card P.toSubgroup = 3 :=
    sylow_card_prime_pow_one (p := 3) (a := 4) (by omega) (by decide) hcard P
  let P₀ : Sylow 3 G := default
  have hP0_idx : P₀.toSubgroup.index = 4 := by
    have hmul := P₀.toSubgroup.card_mul_index; rw [hP_card P₀, hcard] at hmul; omega
  have hsylow_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have hle := Nat.le_of_dvd (by omega) (hP0_idx ▸ Sylow.card_dvd_index P₀)
    have hmod : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos; omega
  rcases hsylow_cases with hsy1 | hsy4
  · have hP0_norm : P₀.toSubgroup.Normal := sylow_normal_of_card_eq_one hsy1 P₀
    have _ : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp hsy1).1
    obtain ⟨a, haP, ha1, ha3, _, hP0_eq⟩ :=
      exists_gen_of_prime_card_subgroup P₀.toSubgroup (by decide) (hP_card P₀)
    have hP0_cases : ∀ x ∈ P₀.toSubgroup, x = 1 ∨ x = a ∨ x = a⁻¹ := fun x hx ↦ by
      rw [hP0_eq] at hx
      obtain ⟨i, hi, rfl⟩ := zpowers_mem_pow_lt (by omega : 0 < 3) ha3 hx
      have ha_inv : a ^ 2 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha3])
      interval_cases i <;> simp [ha_inv]
    let C : Subgroup G := Subgroup.centralizer ({a} : Set G)
    have hmemC (g : G) : g ∈ C ↔ a * g = g * a := by simp [C, Subgroup.mem_centralizer_iff]
    have hP0_le_C : P₀.toSubgroup ≤ C := fun y hy ↦ (hmemC y).mpr <| by
      rw [hP0_eq] at hy; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ((Commute.refl a).zpow_right m).eq
    have hC_ne_top : C ≠ ⊤ := fun hC_top ↦ by
      have hP0_center : P₀.toSubgroup ≤ Subgroup.center G := fun x hx ↦ by
        rw [hP0_eq] at hx; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact Subgroup.mem_center_iff.mpr fun g ↦
          ((Commute.symm ((hmemC g).mp (hC_top ▸ Subgroup.mem_top g))).zpow_right m).eq
      have _ : Fact (Nat.Prime 2) := ⟨by decide⟩; let Q : Sylow 2 G := default
      have hQ_card : Nat.card Q.toSubgroup = 4 := by
        rw [Sylow.card_eq_multiplicity Q, hcard, show (12 : ℕ) = 3 * 2 ^ 2 by decide,
          Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add,
          Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same]; decide
      have hQ_comm := isMulCommutative_of_prime_sq_card (p := 2) (by decide) hQ_card
      exact hnc (isMulCommutative_of_union_comm_sup_eq_top P₀.toSubgroup Q.toSubgroup
        (sup_eq_top_of_coprime_card _ _ (hP_card P₀) hQ_card (by decide) hcard)
        (fun x hx y _ ↦ (Subgroup.mem_center_iff.mp (hP0_center hx) y).symm)
        (fun x hx y hy ↦ congrArg Subtype.val (hQ_comm.1.comm ⟨x, hx⟩ ⟨y, hy⟩))
        (fun x hx y _ ↦ (Subgroup.mem_center_iff.mp (hP0_center hx) y).symm))
    have hconj_not_mem (g : G) (hgC : g ∉ C) : g * a * g⁻¹ = a⁻¹ := by
      have hne1 : g * a * g⁻¹ ≠ 1 := fun h1 ↦ ha1 <| by
        simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
          congrArg (fun z ↦ g⁻¹ * z * g) h1
      rcases hP0_cases (g * a * g⁻¹) (hP0_norm.conj_mem a haP g) with h1 | h2 | h3
      · exact absurd h1 hne1
      · exfalso; apply hgC; rw [hmemC]
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using (congrArg (· * g) h2).symm
      · exact h3
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, g₀ ∉ C := by
      by_contra hall; push Not at hall; exact hC_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    have hC_idx : C.index = 2 := by
      rw [Subgroup.index_eq_two_iff]; refine ⟨g₀, fun y ↦ ?_⟩
      by_cases hyC : y ∈ C
      · refine Or.inr ⟨hyC, fun hyg ↦ hg₀ ?_⟩
        simpa only [inv_mul_cancel_left] using C.mul_mem (C.inv_mem hyC) hyg
      · refine Or.inl ⟨(hmemC (y * g₀)).mpr ?_, hyC⟩
        have hinv_a : (y * g₀) * a * (y * g₀)⁻¹ = a := by
          calc (y * g₀) * a * (y * g₀)⁻¹ = y * (g₀ * a * g₀⁻¹) * y⁻¹ := by group
            _ = (y * a * y⁻¹)⁻¹ := by rw [hconj_not_mem g₀ hg₀]; group
            _ = a := by rw [hconj_not_mem y hyC, inv_inv]
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using
          (congrArg (· * (y * g₀)) hinv_a).symm
    have hC_card : Nat.card C = 6 := by
      have hmul := C.card_mul_index; rw [hC_idx, hcard] at hmul; omega
    let _ := Fintype.ofFinite C
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩; let Q₂ : Sylow 2 C := default
    have hQ2_card : Nat.card Q₂.toSubgroup = 2 :=
      sylow_card_prime_pow_one (p := 2) (a := 3) (by omega) (by decide) hC_card Q₂
    obtain ⟨b, _, hb1, hb2_C, _, hQ2_eq⟩ :=
      exists_gen_of_prime_card_subgroup Q₂.toSubgroup (by decide) hQ2_card
    let P₀C : Subgroup C := P₀.toSubgroup.subgroupOf C
    have hP0C_card : Nat.card P₀C = 3 := by
      rw [← hP_card P₀]; exact Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hP0_le_C y.2⟩, y.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
    have hC_comm : IsMulCommutative C := by
      have hcommP : ∀ x ∈ P₀C, ∀ y : C, (x : G) * y = y * x := fun x hx y ↦ by
        have hxP : (x : G) ∈ P₀.toSubgroup := hx
        rw [hP0_eq] at hxP; obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hxP
        rw [← hm]; exact (Commute.zpow_left ((hmemC y).mp y.2) m).eq
      have hQ2_comm := isMulCommutative_of_prime_card (by decide) hQ2_card
      exact isMulCommutative_of_union_comm_sup_eq_top P₀C Q₂.toSubgroup
        (sup_eq_top_of_coprime_card P₀C Q₂.toSubgroup hP0C_card hQ2_card (by decide) hC_card)
        (fun x hx y _ ↦ Subtype.ext (hcommP x hx y))
        (fun x hx y hy ↦ congrArg Subtype.val (hQ2_comm.1.comm ⟨x, hx⟩ ⟨y, hy⟩))
        (fun x hx y _ ↦ Subtype.ext (hcommP x hx y))
    have _ : Unique (Sylow 2 C) := Sylow.unique_of_normal Q₂ inferInstance
    have hC_pow4 (x : C) : (x : G) ^ 4 = 1 ↔ x = 1 ∨ x = b := by
      refine ⟨fun hx4G ↦ ?_, ?_⟩
      · have hx4 : x ^ 4 = 1 :=
          Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using hx4G)
        have hx6 : x ^ 6 = 1 := by rw [← hC_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        have hx2 : x ^ 2 = 1 := by
          calc x ^ 2 = x ^ 2 * x ^ 4 := by rw [hx4, mul_one]
            _ = 1 := by rw [← pow_add, hx6]
        have hxQ : x ∈ Q₂.toSubgroup := by
          rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp
              (orderOf_dvd_of_pow_eq_one hx2) with h1 | h2
          · rw [orderOf_eq_one_iff.mp h1]; exact Q₂.toSubgroup.one_mem
          · obtain ⟨Q', hQ'⟩ := exists_sylow_of_orderOf_eq h2; exact (Subsingleton.elim Q' Q₂) ▸ hQ'
        rw [hQ2_eq] at hxQ
        obtain ⟨i, hi, rfl⟩ := zpowers_mem_pow_lt (by omega : 0 < 2) hb2_C hxQ
        interval_cases i <;> simp
      · rintro (rfl | hxb); · simp
        rw [hxb]; exact congrArg Subtype.val (show b ^ 4 = 1 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hb2_C, one_pow])
    have hy_outside (y : G) (hyC : y ∉ C) : y ^ 4 = 1 := by
      let z : C := ⟨y ^ 2, pow_two_mem_of_index_two hC_idx y⟩
      have hz6 : z ^ 6 = 1 := by rw [← hC_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hy12 : (y ^ 4) ^ 3 = 1 :=
        calc (y ^ 4) ^ 3 = ((z ^ 6 : C) : G) := by simp [z, ← pow_mul]
          _ = 1 := by rw [hz6]; rfl
      by_contra hy4
      have hord3 : orderOf (y ^ 4) = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (orderOf_dvd_of_pow_eq_one hy12)).resolve_left (mt orderOf_eq_one_iff.mp hy4)
      obtain ⟨Q, hQ⟩ := exists_sylow_of_orderOf_eq hord3
      have hy4P : y ^ 4 ∈ P₀.toSubgroup := (Subsingleton.elim Q P₀) ▸ hQ
      have hcomm4 : Commute y (y ^ 4) := (Commute.refl y).pow_right 4
      rcases hP0_cases (y ^ 4) hy4P with h1 | ha_eq | hainv_eq
      exacts [hy4 h1, hyC ((hmemC y).mpr (ha_eq ▸ hcomm4.symm.eq)),
        hyC ((hmemC y).mpr (by simpa [hainv_eq] using hcomm4.inv_right.symm.eq))]
    have hmem (x : G) : x ∈ Monoid.powEqSet 4 (1 : G) ↔
        (x = (1 : G) ∨ x = (b : G)) ∨ x ∉ C := by
      rw [Monoid.mem_powEqSet_iff]; by_cases hxC : x ∈ C
      · refine ⟨fun hx4 ↦ Or.inl ?_, ?_⟩
        · rcases (hC_pow4 ⟨x, hxC⟩).mp hx4 with h1 | h2 <;>
            [exact Or.inl (congrArg Subtype.val h1); exact Or.inr (congrArg Subtype.val h2)]
        · rintro ((rfl | rfl) | hnot)
          exacts [one_pow 4, (hC_pow4 b).mpr (Or.inr rfl), absurd hxC hnot]
      · exact ⟨fun _ ↦ Or.inr hxC, fun _ ↦ hy_outside x hxC⟩
    have hpow_card : Nat.card (Monoid.powEqSet 4 (1 : G)) = 8 := by
      rw [natCard_eq_two_add_compl_of_subgroup C C.one_mem b.2 (fun h ↦ hb1 (Subtype.ext h.symm))
        hmem, hcard, hC_card]
    exact not_isDivisiblePowerGroup_of_powEqSet_not_dvd (n := 4) (by omega) 1
      (by rw [hpow_card]; omega) (by rw [hpow_card, hcard]; decide)
  · let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (Sylow 3 G)
    have hmem (x : G) : x ∈ Monoid.powEqSet 3 (1 : G) ↔
        x = 1 ∨ ∃ P : Sylow 3 G, x ∈ P.toSubgroup ∧ x ≠ 1 := by
      rw [Monoid.mem_powEqSet_iff]; refine ⟨fun hx3 ↦ ?_, ?_⟩
      · by_cases hx1 : x = 1; · exact Or.inl hx1
        have hord3 : orderOf x = 3 := ((Nat.dvd_prime (by decide)).mp
          (orderOf_dvd_of_pow_eq_one hx3)).resolve_left (mt orderOf_eq_one_iff.mp hx1)
        obtain ⟨P, hP⟩ := exists_sylow_of_orderOf_eq hord3; exact Or.inr ⟨P, hP, hx1⟩
      · rintro (rfl | ⟨P, hxP, _⟩); · exact one_pow 3
        exact hP_card P ▸ pow_natCard_subgroup_eq_one P.toSubgroup x hxP
    have huniqP (P Q : Sylow 3 G) (x : G)
        (hxP : x ∈ P.toSubgroup) (hxQ : x ∈ Q.toSubgroup) (hx1 : x ≠ 1) : P = Q := by
      have hx3 : x ^ 3 = 1 := hP_card P ▸ pow_natCard_subgroup_eq_one P.toSubgroup x hxP
      have hord3 : orderOf x = 3 := ((Nat.dvd_prime (by decide)).mp
        (orderOf_dvd_of_pow_eq_one hx3)).resolve_left (mt orderOf_eq_one_iff.mp hx1)
      have hz_card : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hord3]
      exact Sylow.ext ((Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxP)
        (by rw [hz_card, hP_card P])).symm.trans
        (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxQ) (by rw [hz_card, hP_card Q])))
    let t : Sylow 3 G → Finset G := fun P ↦ Finset.univ.filter fun x ↦ x ∈ P.toSubgroup ∧ x ≠ 1
    have ht_card (P : Sylow 3 G) : (t P).card = 2 := by
      let sP : Finset G := Finset.univ.filter fun x ↦ x ∈ P.toSubgroup
      have hsP_card : sP.card = 3 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hP_card P
      rw [show t P = sP.erase 1 by ext x; simp [t, sP, and_comm], Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.toSubgroup.one_mem⟩), hsP_card]
    have ht_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow 3 G))) t := by
      intro P _ Q _ hPQ; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hxP hxQ
      rw [Finset.mem_filter] at hxP hxQ; exact hPQ (huniqP P Q x hxP.2.1 hxQ.2.1 hxP.2.2)
    have hpow_card : Nat.card (Monoid.powEqSet 3 (1 : G)) = 9 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
        show (Finset.univ.filter fun x : G ↦ x ∈ Monoid.powEqSet 3 (1 : G)) =
          insert 1 (Finset.univ.biUnion t) by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_biUnion, t]; exact hmem x,
        Finset.card_insert_of_notMem (by simp [t]), Finset.card_biUnion ht_disj]
      simp_rw [ht_card]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hsy4]; decide
    exact not_isDivisiblePowerGroup_of_powEqSet_not_dvd (n := 3) (by omega) 1
      (by rw [hpow_card]; omega) (by rw [hpow_card, hcard]; decide)

private lemma isMulCommutative_of_card_fifteen {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 15) : IsMulCommutative G := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩; have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 3 G := default; let Q : Sylow 5 G := default
  have hP_card : Nat.card P.toSubgroup = 3 :=
    sylow_card_prime_pow_one (p := 3) (a := 5) (by omega) (by decide) hcard P
  have hQ_card : Nat.card Q.toSubgroup = 5 :=
    sylow_card_prime_pow_one (p := 5) (a := 3) (by omega) (by decide) hcard Q
  have hP_idx : P.toSubgroup.index = 5 := by
    have hmul := P.toSubgroup.card_mul_index; rw [hP_card, hcard] at hmul; omega
  have hQ_idx : Q.toSubgroup.index = 3 := by
    have hmul := Q.toSubgroup.card_mul_index; rw [hQ_card, hcard] at hmul; omega
  have hsy3_one : Nat.card (Sylow 3 G) = 1 := by
    have hdvd : Nat.card (Sylow 3 G) ∣ 5 := hP_idx ▸ Sylow.card_dvd_index P
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hmod : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    interval_cases h : Nat.card (Sylow 3 G) <;> first | rfl | omega
  have hsy5_one : Nat.card (Sylow 5 G) = 1 := by
    have hle := Nat.le_of_dvd (by omega) (hQ_idx ▸ Sylow.card_dvd_index Q)
    have hmod : Nat.card (Sylow 5 G) % 5 = 1 := card_sylow_modEq_one 5 G
    have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos; omega
  have hP_norm := sylow_normal_of_card_eq_one hsy3_one P
  have hQ_norm := sylow_normal_of_card_eq_one hsy5_one Q
  have hPQ_inf : P.toSubgroup ⊓ Q.toSubgroup = ⊥ := by
    apply Subgroup.eq_bot_of_card_eq
    have hd3 := Subgroup.card_dvd_of_le (H := P.toSubgroup ⊓ Q.toSubgroup)
      (K := P.toSubgroup) inf_le_left
    have hd5 := Subgroup.card_dvd_of_le (H := P.toSubgroup ⊓ Q.toSubgroup)
      (K := Q.toSubgroup) inf_le_right
    rw [hP_card] at hd3; rw [hQ_card] at hd5
    exact Nat.dvd_one.mp ((by decide : Nat.Coprime 3 5) ▸ Nat.dvd_gcd hd3 hd5)
  have hP_comm := isMulCommutative_of_prime_card (by decide) hP_card
  have hQ_comm := isMulCommutative_of_prime_card (by decide) hQ_card
  refine isMulCommutative_of_union_comm_sup_eq_top P.toSubgroup Q.toSubgroup
    (sup_eq_top_of_coprime_card P.toSubgroup Q.toSubgroup hP_card hQ_card (by decide) hcard)
    (fun x hx y hy ↦ congrArg Subtype.val (hP_comm.1.comm ⟨x, hx⟩ ⟨y, hy⟩))
    (fun x hx y hy ↦ congrArg Subtype.val (hQ_comm.1.comm ⟨x, hx⟩ ⟨y, hy⟩)) fun x hx y hy ↦ ?_
  have hPmem : x * y * x⁻¹ * y⁻¹ ∈ P.toSubgroup := by
    rw [show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group]
    exact P.toSubgroup.mul_mem hx (hP_norm.conj_mem x⁻¹ (P.toSubgroup.inv_mem hx) y)
  have hbot : x * y * x⁻¹ * y⁻¹ = 1 := Subgroup.mem_bot.mp (hPQ_inf ▸ ⟨hPmem,
    Q.toSubgroup.mul_mem (hQ_norm.conj_mem y hy x) (Q.toSubgroup.inv_mem hy)⟩)
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = y * x := by rw [hbot, one_mul]

/-- No non-abelian finite group of order strictly less than $16$ lies in $\mathcal{D}$. -/
theorem not_isDivisiblePowerGroup_of_card_lt_sixteen {G : Type*} [Group G] [Finite G]
    (hlt : Nat.card G < 16) (hnc : ¬ IsMulCommutative G) : ¬ IsDivisiblePowerGroup G := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  interval_cases hcard : Nat.card G
  · have _ : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact absurd (isMulCommutative_iff.mpr fun _ _ ↦ Subsingleton.elim _ _) hnc
  · exact absurd (isMulCommutative_of_prime_card (p := 2) (by decide) hcard) hnc
  · exact absurd (isMulCommutative_of_prime_card (p := 3) (by decide) hcard) hnc
  · exact absurd
      (isMulCommutative_of_prime_sq_card (p := 2) (by decide) (by rw [hcard]; decide)) hnc
  · exact absurd (isMulCommutative_of_prime_card (p := 5) (by decide) hcard) hnc
  · exact not_isDivisiblePowerGroup_of_card_two_mul_prime (p := 3) (by decide) (by omega) hcard hnc
  · exact absurd (isMulCommutative_of_prime_card (p := 7) (by decide) hcard) hnc
  · exact not_isDivisiblePowerGroup_of_card_eight hcard hnc
  · exact absurd
      (isMulCommutative_of_prime_sq_card (p := 3) (by decide) (by rw [hcard]; decide)) hnc
  · exact not_isDivisiblePowerGroup_of_card_two_mul_prime (p := 5) (by decide) (by omega) hcard hnc
  · exact absurd (isMulCommutative_of_prime_card (p := 11) (by decide) hcard) hnc
  · exact not_isDivisiblePowerGroup_of_card_twelve hcard hnc
  · exact absurd (isMulCommutative_of_prime_card (p := 13) (by decide) hcard) hnc
  · exact not_isDivisiblePowerGroup_of_card_two_mul_prime (p := 7) (by decide) (by omega) hcard hnc
  · exact absurd (isMulCommutative_of_card_fifteen hcard) hnc

private lemma isDivisiblePowerGroup_of_pow_eq_one_and_powEqSet_dvd {G : Type*}
    [Group G] [Finite G] {E : ℕ} (hE_pos : 0 < E) (hpowE : ∀ g : G, g ^ E = 1)
    (hfib : ∀ n : ℕ, 0 < n → n < E → ∀ l : G,
      Nat.card (Monoid.powEqSet n l) = 0 ∨ Nat.card (Monoid.powEqSet n l) ∣ Nat.card G) :
    IsDivisiblePowerGroup G := by
  classical
  let _ := Fintype.ofFinite G; rw [isDivisiblePowerGroup_iff]; intro n L _ hL hne
  have hexp_dvd : Monoid.exponent G ∣ E := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpowE
  by_cases hdvd : E ∣ n
  · have h21 := lemma2_1_i hL (hexp_dvd.trans hdvd)
    have hL_eq : L = {1} := by
      by_contra hLne; obtain ⟨S, hS⟩ := hne
      have _ : Nonempty (setPowSol n L) := ⟨⟨S, hS⟩⟩; exact Nat.card_pos.ne' (h21.1 hLne)
    have hL_card : Nat.card ({1} : Set G) = 1 := by rw [Nat.card_coe_set_eq, Set.ncard_singleton]
    rw [h21.2 hL_eq, hL_eq, hL_card, pow_one, natCard_nonemptySubsets]
  · let r := n % E
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hdvd (Nat.dvd_of_mod_eq_zero hr0)
    have hr_lt : r < E := Nat.mod_lt n hE_pos
    have hpow_eq (x : G) : x ^ n = x ^ r := by
      calc x ^ n = (x ^ E) ^ (n / E) * x ^ r := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        _ = x ^ r := by rw [hpowE x, one_pow, one_mul]
    have hset_eq (l : G) : Monoid.powEqSet n l = Monoid.powEqSet r l := by
      ext x; simp only [Monoid.mem_powEqSet_iff, hpow_eq x]
    let _ := Fintype.ofFinite L
    rw [natCard_setPowSol_eq_prod hL, natCard_nonemptySubsets, Nat.card_eq_fintype_card,
      ← show (∏ _ ∈ L.toFinset, (2 ^ Fintype.card G - 1)) = (2 ^ Fintype.card G - 1) ^ Nat.card L
        by rw [Finset.prod_const, Set.toFinset_card, Nat.card_eq_fintype_card]]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun l hl ↦ ?_
    have hne_l : (Monoid.powEqSet n l).Nonempty :=
      (setPowSol_nonempty_iff hL).mp hne l (Set.mem_toFinset.mp hl)
    have hpos_l : 0 < Nat.card (Monoid.powEqSet r l) := by
      rw [← hset_eq l]; have _ : Nonempty (Monoid.powEqSet n l) := hne_l.to_subtype
      exact Nat.card_pos
    rw [hset_eq l, ← Nat.card_eq_fintype_card]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 ((hfib r hr_pos hr_lt l).resolve_left hpos_l.ne')

private lemma natCard_powEqSet_of_coprime {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hcop : Nat.Coprime n (Monoid.exponent G)) (l : G) :
    Nat.card (Monoid.powEqSet n l) = 1 := by
  have h1 := lemma2_1_ii (L := {l}) ⟨l, rfl⟩ hcop; rw [natCard_setPowSol_singleton] at h1
  set a := Nat.card (Monoid.powEqSet n l)
  rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | hgt
  · rw [show a = 0 by omega] at h1; omega
  · exact ha1
  · have h4 : 4 ≤ 2 ^ a := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hgt; omega

private lemma natCard_powEqSet_mul_of_coprime {G : Type*} [Group G] [Finite G]
    {k : ℕ} (hcop : Nat.Coprime k (Monoid.exponent G)) (d : ℕ) (l : G) :
    Nat.card (Monoid.powEqSet (k * d) l) = Nat.card (Monoid.powEqSet d l) := by
  let eG : G ≃ G := Equiv.ofBijective (fun x : G ↦ x ^ k) ⟨fun x y hxy ↦ by
    have _ : Subsingleton (Monoid.powEqSet k (y ^ k)) := Finite.card_le_one_iff_subsingleton.mp
      (le_of_eq (natCard_powEqSet_of_coprime hcop (y ^ k)))
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨x, Monoid.mem_powEqSet_iff.mpr hxy⟩ : Monoid.powEqSet k (y ^ k))
      ⟨y, Monoid.mem_powEqSet_iff.mpr rfl⟩), fun z ↦ by
    have hpos : 0 < Nat.card (Monoid.powEqSet k z) := by
      rw [natCard_powEqSet_of_coprime hcop z]; omega
    obtain ⟨x, hx⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨x, Monoid.mem_powEqSet_iff.mp hx⟩⟩
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨eG x.1, by
        rw [Monoid.mem_powEqSet_iff]; change (x.1 ^ k) ^ d = l
        rw [← pow_mul]; exact Monoid.mem_powEqSet_iff.mp x.2⟩
      invFun := fun y ↦ ⟨eG.symm y.1, by
        rw [Monoid.mem_powEqSet_iff, pow_mul]; change (eG (eG.symm y.1)) ^ d = l
        rw [eG.apply_symm_apply]; exact Monoid.mem_powEqSet_iff.mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (eG.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eG.apply_symm_apply y.1) }

private lemma natCard_powEqSet_via_equiv {G P : Type*} [Group G] [Fintype P] [DecidableEq P]
    {n : ℕ} (e : G ≃ P) (f : P → P) (hf : ∀ g : G, e (g ^ n) = f (e g)) (l : G) :
    Nat.card (Monoid.powEqSet n l) = (Finset.univ.filter fun p : P ↦ f p = e l).card := by
  let eFib : Monoid.powEqSet n l ≃ {p : P // f p = e l} :=
    { toFun := fun x ↦ ⟨e x.1, by rw [← hf, Monoid.mem_powEqSet_iff.mp x.2]⟩
      invFun := fun p ↦ ⟨e.symm p.1, by
        rw [Monoid.mem_powEqSet_iff]; apply e.injective; rw [hf, e.apply_symm_apply, p.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun p ↦ Subtype.ext (e.apply_symm_apply p.1) }
  rw [Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma isDivisiblePowerGroup_of_order16_exp_dvd_four {G P : Type*} [Group G] [Finite G]
    [Fintype P] [DecidableEq P] (hcard : Nat.card G = 16) (hpow4 : ∀ g : G, g ^ 4 = 1)
    (e : G ≃ P) (sqMap : P → P) (hsq : ∀ g : G, e (g ^ 2) = sqMap (e g))
    (hdec : ∀ q : P, (Finset.univ.filter fun p ↦ sqMap p = q).card = 0 ∨
      (Finset.univ.filter fun p ↦ sqMap p = q).card ∣ 16) : IsDivisiblePowerGroup G := by
  have hexp_dvd : Monoid.exponent G ∣ 4 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow4
  refine isDivisiblePowerGroup_of_pow_eq_one_and_powEqSet_dvd (E := 4) (by omega) hpow4 ?_
  intro n hn hlt l; interval_cases n
  · right; rw [natCard_powEqSet_of_coprime (Nat.Coprime.coprime_dvd_right hexp_dvd (by decide)),
      hcard]; decide
  · rw [natCard_powEqSet_via_equiv e sqMap hsq l, hcard]; exact hdec (e l)
  · right; rw [natCard_powEqSet_of_coprime (Nat.Coprime.coprime_dvd_right hexp_dvd (by decide)),
      hcard]; decide

private lemma pow_four_eq_sq_sq {M : Type*} [Monoid M] (x : M) : x ^ 4 = (x ^ 2) ^ 2 :=
  pow_mul x 2 2

private lemma pow_eight_eq_pow_four_sq {M : Type*} [Monoid M] (x : M) : x ^ 8 = (x ^ 4) ^ 2 :=
  pow_mul x 4 2

private lemma zmod_four_add_val_mod_two (x y : ZMod 4) :
    (x + y).val % 2 = (x.val % 2 + y.val % 2) % 2 := by revert x y; decide

private def modTwoAction {N : Type*} [Group N] (φ : MulAut N) (hφ : φ * φ = 1) :
    Multiplicative (ZMod 4) →* MulAut N where
  toFun k := if (Multiplicative.toAdd k).val % 2 = 0 then 1 else φ
  map_one' := by simp
  map_mul' a b := by
    change (if (Multiplicative.toAdd a + Multiplicative.toAdd b : ZMod 4).val % 2 = 0
      then (1 : MulAut N) else φ) = (if (Multiplicative.toAdd a).val % 2 = 0 then 1 else φ) *
      (if (Multiplicative.toAdd b).val % 2 = 0 then 1 else φ)
    rw [zmod_four_add_val_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (Multiplicative.toAdd a).val with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one (Multiplicative.toAdd b).val with hb | hb <;>
      simp [ha, hb, hφ]

/-- Automorphism of $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ sending
$(x, y) \mapsto (x + y, y)$, lifted to `MulAut (Multiplicative (ZMod 2 × ZMod 2))`. -/
def c2SqAutomorphism : MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  AddEquiv.toMultiplicative
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun p ↦ (p.1 + p.2, p.2)
      left_inv := fun p ↦ by revert p; decide
      right_inv := fun p ↦ by revert p; decide
      map_add' := fun p q ↦ by revert p q; decide }

@[simp, grind =]
theorem c2SqAutomorphism_apply (p : ZMod 2 × ZMod 2) :
    c2SqAutomorphism (Multiplicative.ofAdd p) = Multiplicative.ofAdd (p.1 + p.2, p.2) := by rfl

private lemma c2SqAutomorphism_sq : c2SqAutomorphism * c2SqAutomorphism = 1 := by
  ext ⟨p₁, p₂⟩
  · change ((p₁ + p₂) + p₂ : ZMod 2) = p₁; revert p₁ p₂; decide
  · rfl

/-- Semidirect-product action of $\mathbb{Z}/4\mathbb{Z}$ on
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ sending the generator $1$ to
$(x, y) \mapsto (x + y, y)$. -/
def c2SqAction : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  modTwoAction c2SqAutomorphism c2SqAutomorphism_sq

@[simp, grind =]
theorem c2SqAction_apply (k : ZMod 4) (p : ZMod 2 × ZMod 2) :
    c2SqAction (Multiplicative.ofAdd k) (Multiplicative.ofAdd p) =
      if k.val % 2 = 0 then Multiplicative.ofAdd p
      else Multiplicative.ofAdd (p.1 + p.2, p.2) := by
  change (if k.val % 2 = 0 then (1 : MulAut _) else c2SqAutomorphism) (Multiplicative.ofAdd p) = _
  split_ifs <;> simp

/-- The group $C_2^2 \rtimes C_4$ (`SmallGroup(16, 3)`). -/
abbrev C2SqSemidirectC4 : Type :=
  Multiplicative (ZMod 2 × ZMod 2) ⋊[c2SqAction] Multiplicative (ZMod 4)

private def c2SqEquivProd : C2SqSemidirectC4 ≃ (ZMod 2 × ZMod 2) × ZMod 4 where
  toFun g := (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right)
  invFun p := ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv _ := rfl

local instance instFiniteC2SqSemidirectC4 : Finite C2SqSemidirectC4 :=
  Finite.of_equiv _ c2SqEquivProd.symm

/-- $|C_2^2 \rtimes C_4| = 16$. -/
theorem natCard_c2SqSemidirectC4 : Nat.card C2SqSemidirectC4 = 16 := by
  rw [Nat.card_congr c2SqEquivProd, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-- $C_2^2 \rtimes C_4$ is non-abelian. -/
theorem not_isMulCommutative_c2SqSemidirectC4 : ¬ IsMulCommutative C2SqSemidirectC4 := by
  intro hcomm
  let a : C2SqSemidirectC4 := SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))
  let b : C2SqSemidirectC4 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have heq : (a * b).left = (b * a).left := congrArg SemidirectProduct.left (hcomm.1.comm a b)
  have hab : (a * b).left = Multiplicative.ofAdd (0, 1) := by simp [a, b]
  have hba : (b * a).left = Multiplicative.ofAdd (1, 1) := by
    simp [a, b, show ZMod.val (1 : ZMod 4) % 2 = 1 by decide]
  rw [hab, hba] at heq
  have hpair : ((0, 1) : ZMod 2 × ZMod 2) = (1, 1) := Multiplicative.ofAdd.injective heq
  revert hpair; decide

private lemma c2SqSemidirectC4_sq (x y : ZMod 2) (k : ZMod 4) :
    (⟨Multiplicative.ofAdd (x, y), Multiplicative.ofAdd k⟩ : C2SqSemidirectC4) ^ 2 =
      if k.val % 2 = 0 then 1 else ⟨Multiplicative.ofAdd (y, 0), Multiplicative.ofAdd 2⟩ := by
  rw [sq]; split_ifs with hk <;> ext : 1
  · simp only [SemidirectProduct.mul_left, c2SqAction_apply, hk, ↓reduceIte,
      SemidirectProduct.one_left, ← ofAdd_add]
    change Multiplicative.ofAdd ((x, y) + (x, y)) = Multiplicative.ofAdd (0, 0)
    congr 1; revert x y; decide
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.one_right, ← ofAdd_add]
    congr 1; fin_cases k <;> revert hk <;> decide
  · simp only [SemidirectProduct.mul_left, c2SqAction_apply, hk, ↓reduceIte, ← ofAdd_add]
    congr 1; revert x y; decide
  · simp only [SemidirectProduct.mul_right, ← ofAdd_add]
    congr 1; fin_cases k <;> revert hk <;> decide

/-- $C_2^2 \rtimes C_4$ belongs to $\mathcal{D}$. -/
theorem c2SqSemidirectC4_isDivisiblePowerGroup : IsDivisiblePowerGroup C2SqSemidirectC4 := by
  let sqMap : (ZMod 2 × ZMod 2) × ZMod 4 → (ZMod 2 × ZMod 2) × ZMod 4 :=
    fun p ↦ if p.2.val % 2 = 0 then ((0, 0), 0) else ((p.1.2, 0), 2)
  have hg (g : C2SqSemidirectC4) :
      g = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left),
        Multiplicative.ofAdd (Multiplicative.toAdd g.right)⟩ := SemidirectProduct.ext rfl rfl
  refine isDivisiblePowerGroup_of_order16_exp_dvd_four natCard_c2SqSemidirectC4 ?_ c2SqEquivProd
    sqMap ?_ (by decide)
  · intro g; rw [hg g, pow_four_eq_sq_sq, c2SqSemidirectC4_sq]; split_ifs
    · exact one_pow 2
    · rw [c2SqSemidirectC4_sq]; simp [show ZMod.val (2 : ZMod 4) % 2 = 0 by decide]
  · intro g; conv_lhs => rw [hg g, c2SqSemidirectC4_sq]
    by_cases h : (Multiplicative.toAdd g.right).val % 2 = 0
    · simp only [h, ↓reduceIte, c2SqEquivProd, sqMap, Equiv.coe_fn_mk,
        SemidirectProduct.one_left, SemidirectProduct.one_right, toAdd_one]; rfl
    · simp only [h, ↓reduceIte, c2SqEquivProd, sqMap, Equiv.coe_fn_mk, toAdd_ofAdd]

private lemma negAut_sq :
    AddEquiv.toMultiplicative (AddEquiv.neg (ZMod 4)) *
      AddEquiv.toMultiplicative (AddEquiv.neg (ZMod 4)) = 1 := by
  ext x; change -(-Multiplicative.toAdd x) = Multiplicative.toAdd x; exact neg_neg _

/-- Semidirect-product action of $\mathbb{Z}/4\mathbb{Z}$ on $\mathbb{Z}/4\mathbb{Z}$ sending the
generator $1$ to negation $x \mapsto -x$. -/
def c4Action : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)) :=
  modTwoAction (AddEquiv.toMultiplicative (AddEquiv.neg (ZMod 4))) negAut_sq

@[simp, grind =]
theorem c4Action_apply (k x : ZMod 4) :
    c4Action (Multiplicative.ofAdd k) (Multiplicative.ofAdd x) =
      if k.val % 2 = 0 then Multiplicative.ofAdd x else Multiplicative.ofAdd (-x) := by
  change (if k.val % 2 = 0 then (1 : MulAut _)
    else AddEquiv.toMultiplicative (AddEquiv.neg (ZMod 4))) (Multiplicative.ofAdd x) = _
  split_ifs <;> simp

/-- The group $C_4 \rtimes C_4$ (`SmallGroup(16, 4)`). -/
abbrev C4SemidirectC4 : Type :=
  Multiplicative (ZMod 4) ⋊[c4Action] Multiplicative (ZMod 4)

private def c4EquivProd : C4SemidirectC4 ≃ ZMod 4 × ZMod 4 where
  toFun g := (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right)
  invFun p := ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv _ := rfl

local instance instFiniteC4SemidirectC4 : Finite C4SemidirectC4 :=
  Finite.of_equiv _ c4EquivProd.symm

/-- $|C_4 \rtimes C_4| = 16$. -/
theorem natCard_c4SemidirectC4 : Nat.card C4SemidirectC4 = 16 := by
  rw [Nat.card_congr c4EquivProd, Nat.card_prod, Nat.card_zmod]

/-- $C_4 \rtimes C_4$ is non-abelian. -/
theorem not_isMulCommutative_c4SemidirectC4 : ¬ IsMulCommutative C4SemidirectC4 := by
  intro hcomm
  let a : C4SemidirectC4 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let b : C4SemidirectC4 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have heq : (a * b).left = (b * a).left := congrArg SemidirectProduct.left (hcomm.1.comm a b)
  have hab : (a * b).left = Multiplicative.ofAdd (1 : ZMod 4) := by simp [a, b]
  have hba : (b * a).left = Multiplicative.ofAdd (-1 : ZMod 4) := by
    simp [a, b, show ZMod.val (1 : ZMod 4) % 2 = 1 by decide]
  rw [hab, hba] at heq
  have h1 : (1 : ZMod 4) = -1 := Multiplicative.ofAdd.injective heq
  revert h1; decide

private lemma c4SemidirectC4_sq (x k : ZMod 4) :
    (⟨Multiplicative.ofAdd x, Multiplicative.ofAdd k⟩ : C4SemidirectC4) ^ 2 =
      if k.val % 2 = 0 then ⟨Multiplicative.ofAdd (2 * x), Multiplicative.ofAdd 0⟩
      else ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 2⟩ := by
  rw [sq]; split_ifs with hk <;> ext : 1
  · simp only [SemidirectProduct.mul_left, c4Action_apply, hk, ↓reduceIte, ← ofAdd_add]
    congr 1; ring
  · simp only [SemidirectProduct.mul_right, ← ofAdd_add]
    congr 1; fin_cases k <;> revert hk <;> decide
  · simp only [SemidirectProduct.mul_left, c4Action_apply, hk, ↓reduceIte, ← ofAdd_add,
      add_neg_cancel]
  · simp only [SemidirectProduct.mul_right, ← ofAdd_add]
    congr 1; fin_cases k <;> revert hk <;> decide

/-- $C_4 \rtimes C_4$ belongs to $\mathcal{D}$. -/
theorem c4SemidirectC4_isDivisiblePowerGroup : IsDivisiblePowerGroup C4SemidirectC4 := by
  let sqMap : ZMod 4 × ZMod 4 → ZMod 4 × ZMod 4 :=
    fun p ↦ if p.2.val % 2 = 0 then (2 * p.1, 0) else (0, 2)
  have hg (g : C4SemidirectC4) :
      g = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left),
        Multiplicative.ofAdd (Multiplicative.toAdd g.right)⟩ := SemidirectProduct.ext rfl rfl
  refine isDivisiblePowerGroup_of_order16_exp_dvd_four natCard_c4SemidirectC4 ?_ c4EquivProd
    sqMap ?_ (by decide)
  · intro g; rw [hg g, pow_four_eq_sq_sq, c4SemidirectC4_sq]; split_ifs <;> rw [c4SemidirectC4_sq]
    · simp only [show ZMod.val (0 : ZMod 4) % 2 = 0 by decide, ↓reduceIte]; ext : 1
      · change Multiplicative.ofAdd (2 * (2 * Multiplicative.toAdd g.left)) = 1
        rw [show 2 * (2 * Multiplicative.toAdd g.left) = (4 : ZMod 4) * _ by ring,
          show (4 : ZMod 4) = 0 by decide, zero_mul]; rfl
      · rfl
    · simp only [show ZMod.val (2 : ZMod 4) % 2 = 0 by decide, ↓reduceIte, mul_zero]; rfl
  · intro g; conv_lhs => rw [hg g, c4SemidirectC4_sq]
    by_cases h : (Multiplicative.toAdd g.right).val % 2 = 0 <;>
      simp only [h, ↓reduceIte, c4EquivProd, sqMap, Equiv.coe_fn_mk, toAdd_ofAdd]

private def m16EquivProd : ModularMaximalCyclicGroup 2 1 ≃ ZMod 8 × ZMod 2 where
  toFun g := (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right)
  invFun p := ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv _ := rfl

/-- $M_{16}$ (`ModularMaximalCyclicGroup 2 1`) belongs to $\mathcal{D}$. -/
theorem modularMaximalCyclicGroup_two_one_isDivisiblePowerGroup :
    IsDivisiblePowerGroup (ModularMaximalCyclicGroup 2 1) := by
  let sqMap : ZMod 8 × ZMod 2 → ZMod 8 × ZMod 2 :=
    fun p ↦ (2 * p.1 * (1 + (p.2.val : ZMod 8) * 2), 0)
  let pow4Map : ZMod 8 × ZMod 2 → ZMod 8 × ZMod 2 := fun p ↦ (4 * p.1, 0)
  have hg (g : ModularMaximalCyclicGroup 2 1) :
      g = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left),
        Multiplicative.ofAdd (Multiplicative.toAdd g.right)⟩ := SemidirectProduct.ext rfl rfl
  have hsq (i : ZMod 8) (j : ZMod 2) :
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
        ModularMaximalCyclicGroup 2 1) ^ 2 =
      SemidirectProduct.inl (Multiplicative.ofAdd (2 * i * (1 + (j.val : ZMod 8) * 2))) := by
    simpa using ModularMaximalCyclicGroup.sq_mk_two 1 i j
  have hsq_g (g : _) : m16EquivProd (g ^ 2) = sqMap (m16EquivProd g) := by
    conv_lhs => rw [hg g, hsq]
    rfl
  have hpow4 (i : ZMod 8) (j : ZMod 2) :
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
        ModularMaximalCyclicGroup 2 1) ^ 4 =
      SemidirectProduct.inl (Multiplicative.ofAdd (4 * i)) := by
    rw [pow_four_eq_sq_sq, hsq i j]
    change (⟨Multiplicative.ofAdd (2 * i * (1 + (j.val : ZMod 8) * 2)),
      Multiplicative.ofAdd (0 : ZMod 2)⟩ : ModularMaximalCyclicGroup 2 1) ^ 2 = _
    rw [hsq]; congr 2
    rcases zmod_two_eq_zero_or_one j with rfl | rfl <;>
      simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
        zero_mul, add_zero, mul_one, one_mul]
    · ring
    · rw [show 2 * (2 * i * (1 + 2)) = (12 : ZMod 8) * i by ring,
        show (12 : ZMod 8) = 4 by decide]
  have hpow4_g (g : _) : m16EquivProd (g ^ 4) = pow4Map (m16EquivProd g) := by
    conv_lhs => rw [hg g, hpow4]
    rfl
  have hpow8 (g : ModularMaximalCyclicGroup 2 1) : g ^ 8 = 1 := by
    rw [pow_eight_eq_pow_four_sq, hg g, hpow4]
    change (⟨Multiplicative.ofAdd (4 * Multiplicative.toAdd g.left),
      Multiplicative.ofAdd (0 : ZMod 2)⟩ : ModularMaximalCyclicGroup 2 1) ^ 2 = 1
    rw [hsq, show 2 * (4 * Multiplicative.toAdd g.left) *
          (1 + ((0 : ZMod 2).val : ZMod 8) * 2) =
        (8 : ZMod 8) * Multiplicative.toAdd g.left by simp; ring,
      show (8 : ZMod 8) = 0 by decide, zero_mul]; rfl
  have hexp_dvd : Monoid.exponent (ModularMaximalCyclicGroup 2 1) ∣ 8 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow8
  have hfib2 (l : ModularMaximalCyclicGroup 2 1) :
      Nat.card (Monoid.powEqSet 2 l) = 0 ∨
        Nat.card (Monoid.powEqSet 2 l) ∣ Nat.card (ModularMaximalCyclicGroup 2 1) := by
    rw [natCard_powEqSet_via_equiv m16EquivProd sqMap hsq_g l,
      ModularMaximalCyclicGroup.nat_card_two_one]
    exact (by decide : ∀ q : ZMod 8 × ZMod 2,
      (Finset.univ.filter fun p ↦ sqMap p = q).card = 0 ∨
        (Finset.univ.filter fun p ↦ sqMap p = q).card ∣ 16) (m16EquivProd l)
  refine isDivisiblePowerGroup_of_pow_eq_one_and_powEqSet_dvd (E := 8) (by omega) hpow8 ?_
  intro n hn hlt l
  by_cases hcop : Nat.Coprime n 8
  · right; rw [natCard_powEqSet_of_coprime (Nat.Coprime.coprime_dvd_right hexp_dvd hcop),
      ModularMaximalCyclicGroup.nat_card_two_one]; decide
  · have hn_even : n = 2 ∨ n = 4 ∨ n = 6 := by
      interval_cases n <;> first | exact absurd (by decide : Nat.Coprime _ 8) hcop | omega
    rcases hn_even with rfl | rfl | rfl
    · exact hfib2 l
    · rw [natCard_powEqSet_via_equiv m16EquivProd pow4Map hpow4_g l,
        ModularMaximalCyclicGroup.nat_card_two_one]
      exact (by decide : ∀ q : ZMod 8 × ZMod 2,
        (Finset.univ.filter fun p ↦ pow4Map p = q).card = 0 ∨
          (Finset.univ.filter fun p ↦ pow4Map p = q).card ∣ 16) (m16EquivProd l)
    · rw [show 6 = 3 * 2 from rfl, natCard_powEqSet_mul_of_coprime
        (Nat.Coprime.coprime_dvd_right hexp_dvd (by decide))]; exact hfib2 l

/-- $|D_8 \circ C_4| = 16$ where $D_8 \circ C_4 = \mathrm{AlmostExtraspecialTwo}\ 1$. -/
theorem natCard_almostExtraspecialTwo_one : Nat.card (AlmostExtraspecialTwo 1) = 16 := by
  rw [AlmostExtraspecialTwo.natCard_eq]; decide

/-- $D_8 \circ C_4$ (`AlmostExtraspecialTwo 1`) is non-abelian. -/
theorem not_isMulCommutative_almostExtraspecialTwo_one :
    ¬ IsMulCommutative (AlmostExtraspecialTwo 1) := by
  intro hcomm
  have hcomm_eq : commutator (AlmostExtraspecialTwo 1) = ⊥ := by
    rw [eq_bot_iff, _root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _; rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm.1.comm a b
  have hcard1 := Subgroup.card_eq_one.mpr hcomm_eq
  have hcard2 := AlmostExtraspecialTwo.natCard_commutator (n := 1) le_rfl; omega

private def aeEquivProd : AlmostExtraspecialTwo 1 ≃ (ZMod 2 × ZMod 2) × ZMod 4 where
  toFun g := (g.vec 0, g.z)
  invFun p := ⟨fun _ ↦ p.1, p.2⟩
  left_inv g := AlmostExtraspecialTwo.ext (funext fun i ↦ by fin_cases i; rfl) rfl
  right_inv _ := rfl

/-- $D_8 \circ C_4$ (`AlmostExtraspecialTwo 1`) belongs to $\mathcal{D}$. -/
theorem almostExtraspecialTwo_one_isDivisiblePowerGroup :
    IsDivisiblePowerGroup (AlmostExtraspecialTwo 1) := by
  let sqMap : (ZMod 2 × ZMod 2) × ZMod 4 → (ZMod 2 × ZMod 2) × ZMod 4 :=
    fun p ↦ ((0, 0), 2 * p.2 + (if p.1.1 * p.1.2 = 0 then 0 else 2))
  refine isDivisiblePowerGroup_of_order16_exp_dvd_four natCard_almostExtraspecialTwo_one ?_
    aeEquivProd sqMap ?_ (by decide)
  · intro g; rw [pow_four_eq_sq_sq, AlmostExtraspecialTwo.sq_eq, AlmostExtraspecialTwo.sq_eq]
    ext : 1; · rfl
    · rw [symplecticCocycle_zero_left, zmodTwoToFour_zero, add_zero, AlmostExtraspecialTwo.one_z]
      change 2 * (2 * g.z + zmodTwoToFour (symplecticCocycle 2 1 g.vec g.vec)) = 0
      rw [mul_add, ← mul_assoc, (by decide : (2 * 2 : ZMod 4) = 0), zero_mul, zero_add,
        two_mul_zmodTwoToFour]
  · intro g; rw [AlmostExtraspecialTwo.sq_eq]
    have hcoc : zmodTwoToFour (symplecticCocycle 2 1 g.vec g.vec) =
        if (g.vec 0).1 * (g.vec 0).2 = 0 then 0 else 2 := by
      rw [show symplecticCocycle 2 1 g.vec g.vec = (g.vec 0).1 * (g.vec 0).2 by
        rw [symplecticCocycle_def]; simp]
      rcases zmod_two_eq_zero_or_one ((g.vec 0).1 * (g.vec 0).2) with h | h <;> rw [h] <;> decide
    exact Prod.ext rfl (by
      change 2 * g.z + zmodTwoToFour (symplecticCocycle 2 1 g.vec g.vec) = _
      rw [hcoc]; rfl)

/-- Summary of the four smallest non-abelian groups in $\mathcal{D}$: all four have order $16$,
are non-abelian, and belong to $\mathcal{D}$. -/
theorem first_nonabelian_groups_in_classD :
    (Nat.card C2SqSemidirectC4 = 16 ∧ ¬ IsMulCommutative C2SqSemidirectC4 ∧
      IsDivisiblePowerGroup C2SqSemidirectC4) ∧
    (Nat.card C4SemidirectC4 = 16 ∧ ¬ IsMulCommutative C4SemidirectC4 ∧
      IsDivisiblePowerGroup C4SemidirectC4) ∧
    (Nat.card (ModularMaximalCyclicGroup 2 1) = 16 ∧
      ¬ IsMulCommutative (ModularMaximalCyclicGroup 2 1) ∧
      IsDivisiblePowerGroup (ModularMaximalCyclicGroup 2 1)) ∧
    (Nat.card (AlmostExtraspecialTwo 1) = 16 ∧
      ¬ IsMulCommutative (AlmostExtraspecialTwo 1) ∧
      IsDivisiblePowerGroup (AlmostExtraspecialTwo 1)) :=
  ⟨⟨natCard_c2SqSemidirectC4, not_isMulCommutative_c2SqSemidirectC4,
      c2SqSemidirectC4_isDivisiblePowerGroup⟩,
   ⟨natCard_c4SemidirectC4, not_isMulCommutative_c4SemidirectC4,
      c4SemidirectC4_isDivisiblePowerGroup⟩,
   ⟨ModularMaximalCyclicGroup.nat_card_two_one, ModularMaximalCyclicGroup.not_isMulCommutative
      (by decide) 1, modularMaximalCyclicGroup_two_one_isDivisiblePowerGroup⟩,
   ⟨natCard_almostExtraspecialTwo_one, not_isMulCommutative_almostExtraspecialTwo_one,
      almostExtraspecialTwo_one_isDivisiblePowerGroup⟩⟩

end SmallNonAbelianAndOrderSixteen

/-! ### 5. The $\Omega_{\{i\}}(G)$ Divisibility Condition for $p$-Groups in $\mathcal{D}$ -/

section OmegaCondition

/-- Explicit bijection $N_{p^i, \{1\}}(G) \simeq \mathcal{P}^*(\Omega_{\{i\}}(G))$. -/
def setPowSolPowSingletonOneEquiv (G : Type*) [Group G] (p i : ℕ) :
    setPowSol (p ^ i) ({1} : Set G) ≃ nonemptySubsets (orderDivPowSet G p i) :=
  (Equiv.subtypeEquivRight fun _ ↦ by
    rw [mem_setPowSol_singleton_iff, Monoid.powEqSet_one_eq_powSolSet,
      orderDivPowSet_eq_powSolSet]).trans (nonemptySubsetsCoeEquiv (orderDivPowSet G p i))

@[simp, grind =]
theorem setPowSolPowSingletonOneEquiv_apply (G : Type*) [Group G] (p i : ℕ)
    (S : setPowSol (p ^ i) ({1} : Set G)) :
    (setPowSolPowSingletonOneEquiv G p i S : Set (orderDivPowSet G p i)) =
      Subtype.val ⁻¹' S.1 := by
  simp only [setPowSolPowSingletonOneEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    nonemptySubsetsCoeEquiv_apply]

/-- For a finite group $G$ and $p, i \in \mathbb{N}$,
$|N_{p^i, \{1\}}| = 2^{|\Omega_{\{i\}}(G)|} - 1$. -/
theorem natCard_setPowSol_pow_singleton_one (G : Type*) [Group G] [Finite G] (p i : ℕ) :
    Nat.card (setPowSol (p ^ i) ({1} : Set G)) = 2 ^ Nat.card (orderDivPowSet G p i) - 1 := by
  rw [Nat.card_congr (setPowSolPowSingletonOneEquiv G p i), natCard_nonemptySubsets]

/-- If a finite $p$-group $G$ belongs to $\mathcal{D}$, then $|\Omega_{\{i\}}(G)| \mid |G|$
for every $i \in \mathbb{N}$. -/
theorem IsDivisiblePowerGroup.natCard_orderDivPowSet_dvd {G : Type*} [Group G] {p : ℕ}
    [Fact p.Prime] (_ : IsPGroup p G) (hG : IsDivisiblePowerGroup G) (i : ℕ) :
    Nat.card (orderDivPowSet G p i) ∣ Nat.card G := by
  have _ : Finite G := isDivisiblePowerGroup_finite hG
  have hpi_pos : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  have hne : (setPowSol (p ^ i) ({1} : Set G)).Nonempty :=
    (setPowSol_nonempty_iff ⟨1, rfl⟩).mpr fun l hl ↦
      ⟨1, Monoid.mem_powEqSet_iff.mpr (by rw [Set.mem_singleton_iff.mp hl, one_pow])⟩
  have hdiv := (isDivisiblePowerGroup_iff G).mp hG (p ^ i) {1} hpi_pos ⟨1, rfl⟩ hne
  have hL : Nat.card ({1} : Set G) = 1 := by rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [natCard_setPowSol_pow_singleton_one, hL, pow_one, natCard_nonemptySubsets] at hdiv
  exact two_pow_sub_one_dvd_iff.mp hdiv

/-- The subgroup $\langle \Omega_{\{i\}}(G) \rangle$ coincides with $\Omega_i(G)$
(`Subgroup.ohm`). -/
theorem closure_orderDivPowSet_eq_top_ohm (G : Type*) [Group G] (p i : ℕ) :
    Subgroup.closure (orderDivPowSet G p i) = (⊤ : Subgroup G).ohm p i := by
  rw [Subgroup.ohm_def]; congr 1; ext x
  simp only [SetLike.mem_coe, Subgroup.mem_top, true_and, Set.mem_ofPred_eq,
    mem_orderDivPowSet_iff_pow_eq_one]

/-- If $\langle \Omega_{\{i\}}(G) \rangle = \Omega_{\{i\}}(G)$ in a group $G$, then
$|\Omega_{\{i\}}(G)| \mid |G|$. -/
theorem natCard_orderDivPowSet_dvd_of_subgroup_closure {G : Type*} [Group G] (p i : ℕ)
    (hclosed : (Subgroup.closure (orderDivPowSet G p i) : Set G) = orderDivPowSet G p i) :
    Nat.card (orderDivPowSet G p i) ∣ Nat.card G := by
  rw [← hclosed]; exact Subgroup.card_subgroup_dvd_card (Subgroup.closure (orderDivPowSet G p i))

/-- Equivalent `Subgroup.ohm` form of `natCard_orderDivPowSet_dvd_of_subgroup_closure`:
if $\Omega_i(G) = \Omega_{\{i\}}(G)$ as sets, then $|\Omega_{\{i\}}(G)| \mid |G|$. -/
theorem natCard_orderDivPowSet_dvd_of_top_ohm_eq {G : Type*} [Group G] (p i : ℕ)
    (hohm : ((⊤ : Subgroup G).ohm p i : Set G) = orderDivPowSet G p i) :
    Nat.card (orderDivPowSet G p i) ∣ Nat.card G := by
  rw [← hohm]; exact Subgroup.card_subgroup_dvd_card ((⊤ : Subgroup G).ohm p i)

end OmegaCondition

end Papers.arxiv_2603_27026
