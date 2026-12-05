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

public import Mathlib.GroupTheory.Exponent
public import Papers.arxiv_2603_27026.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases

/-!
# General Set-Theoretic Equations on Groups (Section 2, General Results)

This module formalizes the first part of Section 2 (lines 91--152) of Mihai-Silviu Lazorec,
*A set theoretic version of equations on groups*, `arXiv:2603.27026v1`.

For a finite group $G$, $n \in \mathbb{N}$, and a nonempty subset $L \subseteq G$, we prove:
- **Lemma 2.1**:
  1. if $\exp(G) \mid n$, then $|N_{n, L}| = 0$ for $L \ne \{1\}$ and
     $|N_{n, \{1\}}| = 2^{|G|} - 1$;
  2. if $\gcd(n, \exp(G)) = 1$, then $|N_{n, L}| = 1$ via the inverse power-map bijection
     $F_m : \mathcal{P}^*(G) \to \mathcal{P}^*(G)$;
  3. $\gcd(n, |C_G(L)|) \mid |N_{n, l}|$ for every $l \in L$;
  4. if $x \mapsto x^n$ is an endomorphism $f : G \to^* G$, then $N_{n, L} = \emptyset$ when
     $L \not\subseteq \mathrm{Im}(f)$, and $|N_{n, L}| = (2^{|\ker f|} - 1)^{|L|}$ otherwise.
- **Remark & Open Problem 1 context**: $\gcd(n, |C_G(L)|) \mid \sum_{l \in L} |N_{n, l}|$,
  $C_G(L) \le N_G(L)$, $\gcd(n, |N_G(L)|) \mid |\{x \in N_G(L) \mid x^n \in L\}|$, and the
  $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ coset counterexample showing that divisibility can fail
  on a nontrivial coset $g N_G(L) \ne N_G(L)$.
- **Proposition 2.2**: $\sum_{l \in L} |N_{n, l}| = |\{x \in G \mid o_L(x) \mid n\}|$.
- **Theorem 2.3**: $(2^{\gcd(n, |C_G(L)|)} - 1)^{|L|} \mid |N_{n, L}|$, and $|N_{n, L}|$ is
  odd whenever it is nonzero.
- **Corollary 2.4 & comparison**: for a normal subset $L \subseteq G$ partitioned into
  conjugacy classes $\{L_1, \dots, L_k\}$, $\prod_{i=1}^k (2^{\gcd(n, |C_G(L_i)|)} - 1)^{|L_i|}$
  divides $|N_{n, L}|$ and is itself a multiple of $(2^{\gcd(n, |C_G(L)|)} - 1)^{|L|}$.
- **Corollary 2.5 & counterexample**: if $x \mapsto x^n$ is a group homomorphism, then
  $(2^{\gcd(n, |G|)} - 1)^{|L|} \mid |N_{n, L}|$, together with the $S_3$ counterexample
  $n = 2$, $L = \{1, (0\ 1\ 2)\}$ where $|N_{2, L}| = 15$ and $9 \nmid 15$.

## Main declarations

- `lemma2_1_i`, `lemma2_1_i_ne_one`, `lemma2_1_i_singleton_one`
- `nonemptyPowerMapFun`, `nonemptyPowerMapFun_apply`, `lemma2_1_ii`
- `lemma2_1_iii`
- `powEqSet_eq_leftCoset_ker`, `natCard_powEqSet_eq_natCard_ker`,
  `lemma2_1_iv_not_subset`, `lemma2_1_iv_subset`, `lemma2_1_iv`
- `gcd_natCard_centralizer_dvd_sum_natCard_powEqSet`, `centralizer_le_normalizer`,
  `gcd_natCard_normalizer_dvd_natCard_pow_mem_normalizer`,
  `coset_counterexample_perm_fin_three`
- `proposition2_2`, `theorem2_3`
- `corollary2_4`, `theorem2_3_bound_dvd_corollary2_4_bound`
- `corollary2_5`, `corollary2_5_counterexample_perm_fin_three`

## Source correspondence

- `A_set_theoretic_version_of_equations_on_groups-REVISED2.tex`:
  - Section 2 (lines 93--117): Lemma 2.1 (i)--(iv) -> `lemma2_1_i` .. `lemma2_1_iv`.
  - Section 2 (lines 119--124): Remark & $S_3$ coset counterexample ->
    `gcd_natCard_centralizer_dvd_sum_natCard_powEqSet`, `centralizer_le_normalizer`,
    `gcd_natCard_normalizer_dvd_natCard_pow_mem_normalizer`,
    `coset_counterexample_perm_fin_three`.
  - Section 2 (lines 125--127): Proposition 2.2 -> `proposition2_2`.
  - Section 2 (lines 131--138): Theorem 2.3 -> `theorem2_3`.
  - Section 2 (lines 140--145): Corollary 2.4 & strengthening -> `corollary2_4`,
    `theorem2_3_bound_dvd_corollary2_4_bound`.
  - Section 2 (lines 146--151): Corollary 2.5 & $S_3$ counterexample -> `corollary2_5`,
    `corollary2_5_counterexample_perm_fin_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27026

/-! ### 1. Lemma 2.1: Arithmetic and Homomorphism Cases for $N_{n, L}$ -/

section Lemma2_1

private lemma nonemptyPowerMap_eq_singleton_one_of_exponent_dvd {G : Type*} [Group G] {n : ℕ}
    (hdvd : Monoid.exponent G ∣ n) {S : Set G} (hS : S.Nonempty) :
    nonemptyPowerMap n S = {1} := by
  have hpow : ∀ x : G, x ^ n = 1 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hdvd
  ext y
  simp only [mem_nonemptyPowerMap_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, _, rfl⟩
    exact hpow s
  · rintro rfl
    obtain ⟨s, hs⟩ := hS
    exact ⟨s, hs, hpow s⟩

/-- **Lemma 2.1 (i), non-identity case**: if $\exp(G) \mid n$ and $L \neq \{1\}$, then
$|N_{n, L}| = 0$. -/
theorem lemma2_1_i_ne_one {G : Type*} [Group G] {n : ℕ} {L : Set G}
    (hL : L.Nonempty) (hdvd : Monoid.exponent G ∣ n) (hne : L ≠ {1}) :
    Nat.card (setPowSol n L) = 0 := by
  have hemp : setPowSol n L = ∅ := by
    ext S
    simp only [mem_setPowSol_iff_of_nonempty hL, Set.mem_empty_iff_false, iff_false]
    intro hS
    by_cases hSne : S.Nonempty
    · rw [nonemptyPowerMap_eq_singleton_one_of_exponent_dvd hdvd hSne] at hS
      exact hne hS.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne, nonemptyPowerMap_empty] at hS
      exact hL.ne_empty hS.symm
  rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

/-- **Lemma 2.1 (i), identity case**: if $\exp(G) \mid n$, then $|N_{n, \{1\}}| = 2^{|G|} - 1$.
-/
theorem lemma2_1_i_singleton_one {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hdvd : Monoid.exponent G ∣ n) :
    Nat.card (setPowSol n ({1} : Set G)) = 2 ^ Nat.card G - 1 := by
  have heq : setPowSol n ({1} : Set G) = nonemptySubsets G := by
    ext S
    simp only [mem_setPowSol_iff, mem_nonemptySubsets_iff]
    exact ⟨fun h ↦ h.1,
      fun hS ↦ ⟨hS, nonemptyPowerMap_eq_singleton_one_of_exponent_dvd hdvd hS⟩⟩
  rw [heq, natCard_nonemptySubsets]

/-- **Lemma 2.1 (i)**: for a finite group $G$, $n \in \mathbb{N}$, and $L \in \mathcal{P}^*(G)$
with $\exp(G) \mid n$, we have $|N_{n, L}| = 0$ if $L \ne \{1\}$ and
$|N_{n, L}| = 2^{|G|} - 1$ if $L = \{1\}$. -/
theorem lemma2_1_i {G : Type*} [Group G] [Finite G] {n : ℕ} {L : Set G}
    (hL : L.Nonempty) (hdvd : Monoid.exponent G ∣ n) :
    (L ≠ {1} → Nat.card (setPowSol n L) = 0) ∧
      (L = {1} → Nat.card (setPowSol n L) = 2 ^ Nat.card G - 1) := by
  refine ⟨fun hne ↦ lemma2_1_i_ne_one hL hdvd hne, ?_⟩
  rintro rfl
  exact lemma2_1_i_singleton_one hdvd

private lemma exists_mul_modEq_one_of_coprime {n q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime n q) :
    ∃ m : ℕ, n * m ≡ 1 [MOD q] := by
  have hbez := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨Int.toNat (Nat.gcdA n q % (q : ℤ)), ?_⟩
  rw [Nat.ModEq, ← Int.natCast_inj]
  push_cast
  have hnn : 0 ≤ Nat.gcdA n q % (q : ℤ) :=
    Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne')
  rw [Int.toNat_of_nonneg hnn, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have heq : (n : ℤ) * Nat.gcdA n q = 1 - (q : ℤ) * Nat.gcdB n q :=
    eq_sub_of_add_eq hbez.symm
  rw [heq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]

/-- The power map $F_a : \mathcal{P}^*(G) \to \mathcal{P}^*(G)$ defined by
$F_a(S) = \mho^{\{a\}}(S)$. -/
def nonemptyPowerMapFun (G : Type*) [Monoid G] (a : ℕ) (S : nonemptySubsets G) :
    nonemptySubsets G :=
  ⟨nonemptyPowerMap a S.1,
    mem_nonemptySubsets_iff.mpr (nonemptyPowerMap_nonempty (mem_nonemptySubsets_iff.mp S.2))⟩

/-- Evaluation formula for `nonemptyPowerMapFun`. -/
@[simp, grind =]
theorem nonemptyPowerMapFun_apply (G : Type*) [Monoid G] (a : ℕ) (S : nonemptySubsets G) :
    (nonemptyPowerMapFun G a S : Set G) = nonemptyPowerMap a S.1 := by rfl

private lemma nonemptyPowerMap_eq_self_of_modEq_one {G : Type*} [Group G] {k : ℕ}
    (hk : k ≡ 1 [MOD Monoid.exponent G]) (S : Set G) :
    nonemptyPowerMap k S = S := by
  refine nonemptyPowerMap_eq_self_of_forall fun s _ ↦ ?_
  have hk_ord : k ≡ 1 [MOD orderOf s] :=
    Nat.ModEq.of_dvd (Monoid.order_dvd_exponent s) hk
  calc s ^ k = s ^ 1 := pow_eq_pow_iff_modEq.mpr hk_ord
    _ = s := pow_one s

/-- **Lemma 2.1 (ii)**: if $\gcd(n, \exp(G)) = 1$ and $L \in \mathcal{P}^*(G)$, then
$|N_{n, L}| = 1$. In particular, $F_n$ is a bijection on $\mathcal{P}^*(G)$ with inverse
$F_m$ for any $m$ satisfying $nm \equiv 1 \pmod{\exp(G)}$, so $\mho^{\{m\}}(L)$ is the unique
solution in $N_{n, L}$. -/
theorem lemma2_1_ii {G : Type*} [Group G] [Finite G] {n : ℕ} {L : Set G}
    (hL : L.Nonempty) (hcop : Nat.Coprime n (Monoid.exponent G)) :
    Nat.card (setPowSol n L) = 1 := by
  have hexp_pos : 0 < Monoid.exponent G :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨m, hnm⟩ := exists_mul_modEq_one_of_coprime hexp_pos hcop
  have hmn : m * n ≡ 1 [MOD Monoid.exponent G] := by rwa [mul_comm]
  let Fn : nonemptySubsets G ≃ nonemptySubsets G :=
    { toFun := nonemptyPowerMapFun G n
      invFun := nonemptyPowerMapFun G m
      left_inv := fun S ↦ Subtype.ext <| by
        change nonemptyPowerMap m (nonemptyPowerMap n S.1) = S.1
        rw [nonemptyPowerMap_comp, nonemptyPowerMap_eq_self_of_modEq_one hmn]
      right_inv := fun S ↦ Subtype.ext <| by
        change nonemptyPowerMap n (nonemptyPowerMap m S.1) = S.1
        rw [nonemptyPowerMap_comp, nonemptyPowerMap_eq_self_of_modEq_one hnm] }
  let Lsub : nonemptySubsets G := ⟨L, mem_nonemptySubsets_iff.mpr hL⟩
  have heq : setPowSol n L ≃ {S : nonemptySubsets G // Fn S = Lsub} :=
    { toFun := fun S ↦ ⟨⟨S.1, mem_nonemptySubsets_iff.mpr (mem_setPowSol_iff.mp S.2).1⟩,
        Subtype.ext (mem_setPowSol_iff.mp S.2).2⟩
      invFun := fun S ↦ ⟨S.1.1, mem_setPowSol_iff.mpr
        ⟨mem_nonemptySubsets_iff.mp S.1.2, congrArg Subtype.val S.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have huniq : {S : nonemptySubsets G // Fn S = Lsub} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨Fn.symm Lsub, Fn.apply_symm_apply Lsub⟩
      left_inv := fun S ↦ Subtype.ext <| by
        simpa only [Fn.symm_apply_apply] using congrArg Fn.symm S.2.symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (heq.trans huniq), Nat.card_unique]

/-- **Lemma 2.1 (iii)**: for any finite group $G$, $n \in \mathbb{N}$, subset $L \subseteq G$,
and $l \in L$, $\gcd(n, |C_G(L)|)$ divides $|N_{n, l}|$. -/
theorem lemma2_1_iii {G : Type*} [Group G] [Finite G] (n : ℕ) {L : Set G} {l : G}
    (hl : l ∈ L) :
    Nat.gcd n (Nat.card (Subgroup.centralizer L)) ∣ Nat.card (Monoid.powEqSet n l) := by
  have hle : Subgroup.centralizer L ≤ Subgroup.centralizer ({l} : Set G) :=
    Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hl)
  have hdvd_card : Nat.card (Subgroup.centralizer L) ∣
      Nat.card (Subgroup.centralizer ({l} : Set G)) :=
    Subgroup.card_dvd_of_le hle
  have hdvd_gcd : Nat.gcd n (Nat.card (Subgroup.centralizer L)) ∣
      Nat.gcd n (Nat.card (Subgroup.centralizer ({l} : Set G))) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hdvd_card)
  exact hdvd_gcd.trans (theorem1_1 n l)

/-- When $f(x) = x^n$ is a group endomorphism and $f(x) = l$, the root fiber $N_{n, l}$ equals
the left coset $x \ker(f)$. -/
theorem powEqSet_eq_leftCoset_ker {G : Type*} [Group G] {n : ℕ}
    (f : G →* G) (hf : ∀ x : G, f x = x ^ n) {x l : G} (hxl : f x = l) :
    Monoid.powEqSet n l = (fun k : G ↦ x * k) '' (f.ker : Set G) := by
  ext y
  simp only [Monoid.mem_powEqSet_iff, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · intro hy
    refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
    rw [map_mul, map_inv, hxl, hf y, hy, inv_mul_cancel]
  · rintro ⟨k, hk, rfl⟩
    rw [← hf, map_mul, hk, mul_one, hxl]

/-- When $f(x) = x^n$ is a group endomorphism and $l \in \mathrm{Im}(f)$,
$|N_{n, l}| = |\ker f|$. -/
theorem natCard_powEqSet_eq_natCard_ker {G : Type*} [Group G] {n : ℕ}
    (f : G →* G) (hf : ∀ x : G, f x = x ^ n) {l : G} (hl : l ∈ Set.range f) :
    Nat.card (Monoid.powEqSet n l) = Nat.card f.ker := by
  obtain ⟨x, hxl⟩ := hl
  rw [powEqSet_eq_leftCoset_ker f hf hxl]
  exact (Nat.card_congr (Equiv.Set.image (fun k : G ↦ x * k) (f.ker : Set G)
    (mul_right_injective x))).symm

/-- **Lemma 2.1 (iv), outside image**: if $f(x) = x^n$ is an endomorphism and
$L \not\subseteq \mathrm{Im}(f)$, then $N_{n, L} = \emptyset$ and $|N_{n, L}| = 0$. -/
theorem lemma2_1_iv_not_subset {G : Type*} [Group G] {n : ℕ}
    (f : G →* G) (hf : ∀ x : G, f x = x ^ n) {L : Set G} (hnot : ¬ L ⊆ Set.range f) :
    setPowSol n L = ∅ ∧ Nat.card (setPowSol n L) = 0 := by
  have hemp : setPowSol n L = ∅ := by
    ext S
    simp only [mem_setPowSol_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hS
    apply hnot
    intro l hl
    have hl_im : l ∈ nonemptyPowerMap n S := hS.symm ▸ hl
    obtain ⟨s, _, rfl⟩ := mem_nonemptyPowerMap_iff.mp hl_im
    exact ⟨s, hf s⟩
  exact ⟨hemp, by rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]⟩

/-- **Lemma 2.1 (iv), inside image**: if $f(x) = x^n$ is an endomorphism on a finite group $G$,
$L \in \mathcal{P}^*(G)$, and $L \subseteq \mathrm{Im}(f)$, then
$|N_{n, L}| = (2^{|\ker f|} - 1)^{|L|}$. -/
theorem lemma2_1_iv_subset {G : Type*} [Group G] [Finite G] {n : ℕ}
    (f : G →* G) (hf : ∀ x : G, f x = x ^ n) {L : Set G}
    (hL : L.Nonempty) (hsub : L ⊆ Set.range f) :
    Nat.card (setPowSol n L) = (2 ^ Nat.card f.ker - 1) ^ Nat.card L := by
  classical
  let _ := Fintype.ofFinite L
  rw [natCard_setPowSol_eq_prod hL]
  have hterm : ∀ l ∈ L.toFinset,
      2 ^ Nat.card (Monoid.powEqSet n l) - 1 = 2 ^ Nat.card f.ker - 1 := fun l hl ↦ by
    rw [natCard_powEqSet_eq_natCard_ker f hf (hsub (Set.mem_toFinset.mp hl))]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]

/-- **Lemma 2.1 (iv)**: if $f : G \to^* G$ given by $f(x) = x^n$ is a group endomorphism of a
finite group $G$ and $L \in \mathcal{P}^*(G)$, then $N_{n, L} = \emptyset$ when
$L \not\subseteq \mathrm{Im}(f)$, and $|N_{n, L}| = (2^{|\ker f|} - 1)^{|L|}$ when
$L \subseteq \mathrm{Im}(f)$. -/
theorem lemma2_1_iv {G : Type*} [Group G] [Finite G] {n : ℕ}
    (f : G →* G) (hf : ∀ x : G, f x = x ^ n) {L : Set G} (hL : L.Nonempty) :
    (¬ L ⊆ Set.range f → setPowSol n L = ∅ ∧ Nat.card (setPowSol n L) = 0) ∧
      (L ⊆ Set.range f → Nat.card (setPowSol n L) = (2 ^ Nat.card f.ker - 1) ^ Nat.card L) :=
  ⟨fun hnot ↦ lemma2_1_iv_not_subset f hf hnot, fun hsub ↦ lemma2_1_iv_subset f hf hL hsub⟩

end Lemma2_1

/-! ### 2. Remark, Open Problem 1 Context, and Proposition 2.2 -/

section RemarkAndProposition2_2

/-- Consequence of Lemma 2.1 (iii): $\gcd(n, |C_G(L)|)$ divides $\sum_{l \in L} |N_{n, l}|$ for
any finite group $G$, $n \in \mathbb{N}$, and $L \subseteq G$. -/
theorem gcd_natCard_centralizer_dvd_sum_natCard_powEqSet {G : Type*} [Group G] [Finite G]
    (n : ℕ) (L : Set G) [Fintype L] :
    Nat.gcd n (Nat.card (Subgroup.centralizer L)) ∣
      ∑ l ∈ L.toFinset, Nat.card (Monoid.powEqSet n l) :=
  Finset.dvd_sum fun _ hl ↦ lemma2_1_iii n (Set.mem_toFinset.mp hl)

/-- For any subgroup $L \le G$, the centralizer $C_G(L)$ is contained in the normalizer
$N_G(L)$. -/
theorem centralizer_le_normalizer {G : Type*} [Group G] (L : Subgroup G) :
    Subgroup.centralizer (L : Set G) ≤ Subgroup.normalizer (L : Set G) :=
  Subgroup.centralizer_le_normalizer (L : Set G)

/-- For any subgroup $L \le G$ of a finite group $G$ and $n \in \mathbb{N}$,
$\gcd(n, |N_G(L)|)$ divides $|\{x \in N_G(L) \mid x^n \in L\}|$. -/
theorem gcd_natCard_normalizer_dvd_natCard_pow_mem_normalizer {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) (n : ℕ) :
    Nat.gcd n (Nat.card (Subgroup.normalizer (L : Set G))) ∣
      Nat.card {x : Subgroup.normalizer (L : Set G) | (x : G) ^ n ∈ L} := by
  let N := Subgroup.normalizer (L : Set G)
  let LN : Set N := {y : N | (y : G) ∈ L}
  have hLN_norm : ∀ g : N, ∀ y ∈ LN, g * y * g⁻¹ ∈ LN := by
    intro g y hy
    change (g : G) * (y : G) * (g : G)⁻¹ ∈ L
    exact (Subgroup.mem_normalizer_iff.mp g.2 (y : G)).mp hy
  have hset : {x : N | (x : G) ^ n ∈ L} = {x : N | x ^ n ∈ LN} := by
    ext x
    simp [LN]
  rw [hset]
  exact Group.gcd_natCard_dvd_natCard_pow_mem_normalSubset hLN_norm n

private lemma mem_zpowers_swap_iff {G : Type*} [Group G] {s : G} (hs2 : s ^ 2 = 1) (x : G) :
    x ∈ Subgroup.zpowers s ↔ x = 1 ∨ x = s := by
  constructor
  · intro hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hmod_nn : 0 ≤ m % (2 : ℤ) := Int.emod_nonneg m (by omega)
    have hmod_lt : m % (2 : ℤ) < 2 := Int.emod_lt_of_pos m (by omega)
    have hm : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
    have hpow : s ^ m = s ^ (m % 2).toNat := by
      conv_lhs => rw [hm, zpow_add, zpow_mul, zpow_ofNat, hs2, one_zpow, one_mul]
      rw [← zpow_natCast, Int.ofNat_toNat, max_eq_left hmod_nn]
    rw [hpow]
    have ht : (m % 2).toNat < 2 := by omega
    interval_cases (m % 2).toNat
    · left; exact pow_zero s
    · right; exact pow_one s
  · rintro (rfl | rfl)
    · exact (Subgroup.zpowers s).one_mem
    · exact Subgroup.mem_zpowers _

private lemma natCard_pred_eq_card_filter {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    Nat.card {x : α | P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

private lemma natCard_powEqSet_eq_card_filter {M : Type*} [Monoid M] [Fintype M]
    (n : ℕ) (l : M) [DecidablePred fun x : M ↦ x ^ n = l] :
    Nat.card (Monoid.powEqSet n l) = (Finset.univ.filter fun x : M ↦ x ^ n = l).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext; simp

/-- Coset counterexample to extending normalizer divisibility beyond $N_G(L)$: in
$S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ with $L = \langle (1\ 2) \rangle$, $n = 2$, and
$g = (0\ 2) \notin N_{S_3}(L)$, we have $\gcd(2, |N_{S_3}(L)|) = 2$ whereas the coset
$g N_{S_3}(L)$ contains only $1$ element $x$ with $x^2 \in L$, and $2 \nmid 1$. -/
theorem coset_counterexample_perm_fin_three :
    let G := Equiv.Perm (Fin 3)
    let L : Subgroup G := Subgroup.zpowers (Equiv.swap 1 2)
    let g : G := Equiv.swap 0 2
    ¬ L.Normal ∧ g ∉ Subgroup.normalizer (L : Set G) ∧
      Nat.gcd 2 (Nat.card (Subgroup.normalizer (L : Set G))) = 2 ∧
      Nat.card {x : G | (∃ h ∈ Subgroup.normalizer (L : Set G), x = g * h) ∧ x ^ 2 ∈ L} = 1 ∧
      ¬ (2 ∣ 1) := by
  intro G L g
  let s : G := Equiv.swap 1 2
  have hs2 : s ^ 2 = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have hmemL : ∀ x : G, x ∈ L ↔ x = 1 ∨ x = s := fun x ↦ mem_zpowers_swap_iff hs2 x
  have hconj_cancel : ∀ h x y : G, h * x * h⁻¹ = h * y * h⁻¹ → x = y := by
    intro h x y hxy
    have := congrArg (fun z ↦ h⁻¹ * z * h) hxy
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this
  have hmemN_conj : ∀ h : G, h ∈ Subgroup.normalizer (L : Set G) ↔ h * s * h⁻¹ = s := by
    intro h
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hh
      have hmem : h * s * h⁻¹ ∈ L := (hh s).mp (Subgroup.mem_zpowers s)
      rcases (hmemL _).mp hmem with h1 | hs_eq
      · exfalso
        have h1' : h * s * h⁻¹ = h * 1 * h⁻¹ := by rw [h1, mul_one, mul_inv_cancel]
        exact hs1 (hconj_cancel h s 1 h1')
      · exact hs_eq
    · intro hhs x
      rw [hmemL x, hmemL (h * x * h⁻¹)]
      constructor
      · rintro (rfl | rfl)
        · left; simp
        · right; exact hhs
      · rintro (hx1 | hxs)
        · left
          exact hconj_cancel h x 1 (by rw [hx1, mul_one, mul_inv_cancel])
        · right
          exact hconj_cancel h x s (hxs.trans hhs.symm)
  have hmemN_eq : ∀ h : Equiv.Perm (Fin 3),
      h * Equiv.swap 1 2 * h⁻¹ = Equiv.swap 1 2 ↔ h = 1 ∨ h = Equiv.swap 1 2 := by decide
  have hmemN : ∀ h : G, h ∈ Subgroup.normalizer (L : Set G) ↔ h = 1 ∨ h = s := fun h ↦
    (hmemN_conj h).trans (hmemN_eq h)
  have hgN : g ∉ Subgroup.normalizer (L : Set G) := by
    rw [hmemN]
    decide
  have hnotNormal : ¬ L.Normal := by
    intro hN
    exact hgN (Subgroup.normalizer_eq_top (H := L) ▸ Subgroup.mem_top g)
  have hN_card : Nat.card (Subgroup.normalizer (L : Set G)) = 2 := by
    have hsub : (Subgroup.normalizer (L : Set G) : Type) ≃
        {h : Equiv.Perm (Fin 3) // h = 1 ∨ h = Equiv.swap 1 2} :=
      Equiv.subtypeEquivRight hmemN
    rw [Nat.card_congr hsub, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard :
        (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦ h = 1 ∨ h = Equiv.swap 1 2).card = 2 := by
      decide
    simpa only [Finset.mem_univ] using hcard
  have hcoset_card :
      Nat.card {x : G | (∃ h ∈ Subgroup.normalizer (L : Set G), x = g * h) ∧ x ^ 2 ∈ L} =
        1 := by
    have hpred : {x : G | (∃ h ∈ Subgroup.normalizer (L : Set G), x = g * h) ∧ x ^ 2 ∈ L} =
        {x : Equiv.Perm (Fin 3) | (x = g * 1 ∨ x = g * s) ∧ (x ^ 2 = 1 ∨ x ^ 2 = s)} := by
      ext x
      simp only [Set.mem_ofPred_eq, hmemN, hmemL]
      refine and_congr ?_ Iff.rfl
      constructor
      · rintro ⟨h, rfl | rfl, rfl⟩ <;> [left; right] <;> rfl
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨s, Or.inr rfl, rfl⟩
    rw [hpred, natCard_pred_eq_card_filter (α := Equiv.Perm (Fin 3))]
    decide
  refine ⟨hnotNormal, hgN, ?_, hcoset_card, by decide⟩
  rw [hN_card]
  decide

/-- **Proposition 2.2**: for a finite group $G$, subgroup $L \le G$, and $n \in \mathbb{N}$,
$\sum_{l \in L} |N_{n, l}| = |\{x \in G \mid o_L(x) \mid n\}|$. -/
theorem proposition2_2 {G : Type*} [Group G] [Finite G] (L : Subgroup G) [Fintype L] (n : ℕ) :
    (∑ l : L, Nat.card (Monoid.powEqSet n (l : G))) =
      Nat.card {x : G | L.relOrder x ∣ n} := by
  rw [Group.sum_natCard_powEqSet_subgroup, Subgroup.natCard_pow_mem_eq_natCard_relOrder_dvd]

end RemarkAndProposition2_2

/-! ### 3. Theorem 2.3 and Corollaries 2.4--2.5 -/

section Theorem2_3AndCorollaries

private lemma odd_two_pow_sub_one {k : ℕ} (hk : 0 < k) : Odd (2 ^ k - 1) := by
  have hk_ne : k ≠ 0 := hk.ne'
  have heven : Even (2 ^ k) := even_two.pow_of_ne_zero hk_ne
  have hle : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  exact (Nat.odd_sub' hle).mpr (iff_of_true odd_one heven)

private lemma odd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Theorem 2.3**: for a finite group $G$, $n \in \mathbb{N}$, and $L \in \mathcal{P}^*(G)$,
$(2^{\gcd(n, |C_G(L)|)} - 1)^{|L|}$ divides $|N_{n, L}|$. In particular, if $|N_{n, L}| \ne 0$,
then $|N_{n, L}|$ is odd. -/
theorem theorem2_3 {G : Type*} [Group G] [Finite G] (n : ℕ) {L : Set G} (hL : L.Nonempty) :
    (2 ^ Nat.gcd n (Nat.card (Subgroup.centralizer L)) - 1) ^ Nat.card L ∣
        Nat.card (setPowSol n L) ∧
      (Nat.card (setPowSol n L) ≠ 0 → Odd (Nat.card (setPowSol n L))) := by
  classical
  let _ := Fintype.ofFinite L
  have hprod : Nat.card (setPowSol n L) =
      ∏ l ∈ L.toFinset, (2 ^ Nat.card (Monoid.powEqSet n l) - 1) :=
    natCard_setPowSol_eq_prod hL
  constructor
  · have hfac : ∀ l ∈ L.toFinset,
        2 ^ Nat.gcd n (Nat.card (Subgroup.centralizer L)) - 1 ∣
          2 ^ Nat.card (Monoid.powEqSet n l) - 1 := fun l hl ↦
      Nat.pow_sub_one_dvd_pow_sub_one 2 (lemma2_1_iii n (Set.mem_toFinset.mp hl))
    have hdvd : (∏ _ ∈ L.toFinset, (2 ^ Nat.gcd n (Nat.card (Subgroup.centralizer L)) - 1)) ∣
        ∏ l ∈ L.toFinset, (2 ^ Nat.card (Monoid.powEqSet n l) - 1) :=
      Finset.prod_dvd_prod_of_dvd _ _ hfac
    rw [Finset.prod_const, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← hprod] at hdvd
    exact hdvd
  · intro hne
    have hnonempty : ∀ l ∈ L, (Monoid.powEqSet n l).Nonempty :=
      (natCard_setPowSol_ne_zero_iff hL).mp hne
    rw [hprod]
    refine odd_finset_prod L.toFinset _ fun l hl ↦ ?_
    have hl_pos : 0 < Nat.card (Monoid.powEqSet n l) := by
      have : Nonempty (Monoid.powEqSet n l) := (hnonempty l (Set.mem_toFinset.mp hl)).to_subtype
      exact Nat.card_pos
    exact odd_two_pow_sub_one hl_pos

section ConjClassesSection

private lemma conjClass_carrier_subset_of_normal {G : Type*} [Group G] {L : Set G}
    (hL_norm : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L)
    {c : ConjClasses G} (hc : c ∈ L.image ConjClasses.mk) :
    c.carrier ⊆ L := by
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := hc
  have his : IsConj l₀ l :=
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hl)).symm
  obtain ⟨g, rfl⟩ := isConj_iff.mp his
  exact hL_norm g l₀ hl₀

private lemma conjClass_carrier_subset_of_mem_image {G : Type*} [Group G]
    [DecidableEq (ConjClasses G)] {L : Set G} [Fintype L]
    (hL_norm : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L)
    {c : ConjClasses G} (hc : c ∈ L.toFinset.image ConjClasses.mk) :
    c.carrier ⊆ L := by
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hc
  exact conjClass_carrier_subset_of_normal hL_norm ⟨l₀, Set.mem_toFinset.mp hl₀, rfl⟩

private lemma filter_conjClass_eq_carrier_iff {G : Type*} [Group G]
    [DecidableEq (ConjClasses G)] {L : Set G} [Fintype L]
    (hL_norm : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L)
    {c : ConjClasses G} (hc : c ∈ L.toFinset.image ConjClasses.mk) (l : G) :
    l ∈ L.toFinset.filter (fun x ↦ ConjClasses.mk x = c) ↔ l ∈ c.carrier := by
  rw [Finset.mem_filter, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq]
  exact ⟨fun h ↦ h.2,
    fun hl ↦ ⟨conjClass_carrier_subset_of_mem_image hL_norm hc
      (ConjClasses.mem_carrier_iff_mk_eq.mpr hl), hl⟩⟩

private lemma card_filter_conjClass_eq_natCard {G : Type*} [Group G]
    [DecidableEq (ConjClasses G)] {L : Set G} [Fintype L]
    (hL_norm : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L)
    {c : ConjClasses G} (hc : c ∈ L.toFinset.image ConjClasses.mk) :
    (L.toFinset.filter (fun x ↦ ConjClasses.mk x = c)).card = Nat.card c.carrier := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (filter_conjClass_eq_carrier_iff hL_norm hc))

/-- **Corollary 2.4**: for a finite group $G$, $n \in \mathbb{N}$, and a nonempty normal subset
$L \subseteq G$ partitioned into conjugacy classes $\{L_1, \dots, L_k\}$, the product
$\prod_{i=1}^k (2^{\gcd(n, |C_G(L_i)|)} - 1)^{|L_i|}$ divides $|N_{n, L}|$. -/
theorem corollary2_4 {G : Type*} [Group G] [Finite G] [DecidableEq (ConjClasses G)]
    (n : ℕ) {L : Set G} [Fintype L] (hL_ne : L.Nonempty)
    (hL_norm : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) :
    (∏ c ∈ L.toFinset.image ConjClasses.mk,
      (2 ^ Nat.gcd n (Nat.card (Subgroup.centralizer c.carrier)) - 1) ^ Nat.card c.carrier) ∣
        Nat.card (setPowSol n L) := by
  rw [natCard_setPowSol_eq_prod hL_ne]
  have hmaps : ∀ l ∈ L.toFinset, ConjClasses.mk l ∈ L.toFinset.image ConjClasses.mk :=
    fun l hl ↦ Finset.mem_image_of_mem ConjClasses.mk hl
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun c hc ↦ ?_
  have hfac : ∀ l ∈ L.toFinset.filter (fun x ↦ ConjClasses.mk x = c),
      2 ^ Nat.gcd n (Nat.card (Subgroup.centralizer c.carrier)) - 1 ∣
        2 ^ Nat.card (Monoid.powEqSet n l) - 1 := fun l hl ↦ by
    have hl_mem : l ∈ c.carrier :=
      (filter_conjClass_eq_carrier_iff hL_norm hc l).mp hl
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 (lemma2_1_iii n hl_mem)
  have hdvd := Finset.prod_dvd_prod_of_dvd _ _ hfac
  rw [Finset.prod_const, card_filter_conjClass_eq_natCard hL_norm hc] at hdvd
  exact hdvd

/-- Comparison between Corollary 2.4 and Theorem 2.3: when $L \subseteq G$ is a normal subset
of a finite group $G$, the Theorem 2.3 lower bound $(2^{\gcd(n, |C_G(L)|)} - 1)^{|L|}$ divides
the Corollary 2.4 bound $\prod_{i=1}^k (2^{\gcd(n, |C_G(L_i)|)} - 1)^{|L_i|}$. -/
theorem theorem2_3_bound_dvd_corollary2_4_bound {G : Type*} [Group G]
    [DecidableEq (ConjClasses G)] (n : ℕ) {L : Set G} [Fintype L]
    (hL_norm : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) :
    (2 ^ Nat.gcd n (Nat.card (Subgroup.centralizer L)) - 1) ^ Nat.card L ∣
      ∏ c ∈ L.toFinset.image ConjClasses.mk,
        (2 ^ Nat.gcd n (Nat.card (Subgroup.centralizer c.carrier)) - 1) ^
          Nat.card c.carrier := by
  have hmaps : ∀ l ∈ L.toFinset, ConjClasses.mk l ∈ L.toFinset.image ConjClasses.mk :=
    fun l hl ↦ Finset.mem_image_of_mem ConjClasses.mk hl
  have hsum : ∑ c ∈ L.toFinset.image ConjClasses.mk, Nat.card c.carrier = Nat.card L := by
    have hcard_sum :
        ∑ c ∈ L.toFinset.image ConjClasses.mk,
          (L.toFinset.filter (fun x ↦ ConjClasses.mk x = c)).card = L.toFinset.card := by
      simp only [Finset.card_eq_sum_ones]
      exact Finset.sum_fiberwise_of_maps_to hmaps _
    rw [Finset.sum_congr rfl fun c hc ↦ (card_filter_conjClass_eq_natCard hL_norm hc).symm,
      hcard_sum, Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun c hc ↦ ?_
  have hsub : c.carrier ⊆ L := conjClass_carrier_subset_of_mem_image hL_norm hc
  have hcent : Subgroup.centralizer L ≤ Subgroup.centralizer c.carrier :=
    Subgroup.centralizer_le hsub
  have hdvd_card : Nat.card (Subgroup.centralizer L) ∣
      Nat.card (Subgroup.centralizer c.carrier) :=
    Subgroup.card_dvd_of_le hcent
  have hdvd_gcd : Nat.gcd n (Nat.card (Subgroup.centralizer L)) ∣
      Nat.gcd n (Nat.card (Subgroup.centralizer c.carrier)) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hdvd_card)
  exact pow_dvd_pow_of_dvd (Nat.pow_sub_one_dvd_pow_sub_one 2 hdvd_gcd) (Nat.card c.carrier)

end ConjClassesSection

/-- **Corollary 2.5**: if $f : G \to^* G$ given by $f(x) = x^n$ is a group endomorphism of a
finite group $G$ and $L \in \mathcal{P}^*(G)$, then $(2^{\gcd(n, |G|)} - 1)^{|L|}$ divides
$|N_{n, L}|$. -/
theorem corollary2_5 {G : Type*} [Group G] [Finite G] {n : ℕ}
    (f : G →* G) (hf : ∀ x : G, f x = x ^ n) {L : Set G} (hL : L.Nonempty) :
    (2 ^ Nat.gcd n (Nat.card G) - 1) ^ Nat.card L ∣ Nat.card (setPowSol n L) := by
  by_cases hsub : L ⊆ Set.range f
  · rw [lemma2_1_iv_subset f hf hL hsub]
    have hker_card : Nat.card f.ker = Nat.card (Monoid.powEqSet n (1 : G)) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [hf, Monoid.mem_powEqSet_iff])
    have hdvd_ker : Nat.gcd n (Nat.card G) ∣ Nat.card f.ker := by
      rw [hker_card]
      exact Group.gcd_natCard_dvd_natCard_powEqSet_of_mem_center n (Subgroup.one_mem _)
    exact pow_dvd_pow_of_dvd (Nat.pow_sub_one_dvd_pow_sub_one 2 hdvd_ker) (Nat.card L)
  · rw [(lemma2_1_iv_not_subset f hf hsub).2]
    exact dvd_zero _

/-- Counterexample showing Corollaries 2.4 and 2.5 fail when $L$ is not normal and $x \mapsto x^n$
is not a homomorphism: in $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ with $n = 2$ and
$L = \{1, (0\ 1\ 2)\}$, we have $|N_{2, L}| = 15$ while $(2^{\gcd(2, |S_3|)} - 1)^{|L|} = 9$,
and $9 \nmid 15$. -/
theorem corollary2_5_counterexample_perm_fin_three :
    let G := Equiv.Perm (Fin 3)
    let c : G := Equiv.swap 0 1 * Equiv.swap 1 2
    let L : Set G := {1, c}
    ¬ (∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) ∧
      ¬ (∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2) ∧
      Nat.card (setPowSol 2 L) = 15 ∧
      (2 ^ Nat.gcd 2 (Nat.card G) - 1) ^ Nat.card L = 9 ∧
      ¬ (9 ∣ 15) := by
  intro G c L
  have hc1 : c ≠ 1 := by decide
  have hL_ne : L.Nonempty := ⟨1, Or.inl rfl⟩
  have hL_card : Nat.card L = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair hc1.symm]
  have hnot_norm : ¬ (∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) := by
    intro hnorm
    have hmem : Equiv.swap 0 1 * c * (Equiv.swap 0 1)⁻¹ ∈ L :=
      hnorm (Equiv.swap 0 1) c (Or.inr rfl)
    simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact absurd hmem (by decide)
  have hnot_hom : ¬ (∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2) := by
    intro hhom
    have hxy := hhom (Equiv.swap 0 1) (Equiv.swap 1 2)
    exact absurd hxy (by decide)
  have hsol_card : Nat.card (setPowSol 2 L) = 15 := by
    classical
    let _ := Fintype.ofFinite L
    rw [natCard_setPowSol_eq_prod hL_ne]
    have hfin : L.toFinset = {1, c} := by
      ext x
      simp [L]
    rw [hfin, Finset.prod_pair hc1.symm]
    have hpow1 : Nat.card (Monoid.powEqSet 2 (1 : G)) = 4 := by
      rw [natCard_powEqSet_eq_card_filter (M := Equiv.Perm (Fin 3))]
      decide
    have hpowc : Nat.card (Monoid.powEqSet 2 c) = 1 := by
      rw [natCard_powEqSet_eq_card_filter (M := Equiv.Perm (Fin 3))]
      decide
    rw [hpow1, hpowc]
    decide
  have hbound : (2 ^ Nat.gcd 2 (Nat.card G) - 1) ^ Nat.card L = 9 := by
    have hG : Nat.card G = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [hG, hL_card]
    decide
  exact ⟨hnot_norm, hnot_hom, hsol_card, hbound, by decide⟩

end Theorem2_3AndCorollaries

end Papers.arxiv_2603_27026
