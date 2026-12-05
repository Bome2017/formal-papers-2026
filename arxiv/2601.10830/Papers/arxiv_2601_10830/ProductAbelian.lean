module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayman Badawi, "On the $m$-graph of a finite
   Abelian Group", arXiv:2601.10830, https://arxiv.org/abs/2601.10830. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Papers.arxiv_2601_10830.CyclicDiameter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Non-Cyclic Finite Abelian $m$-Graphs: Degrees, Isomorphisms, and Diameter

Formalization of Section 4 (`\label{T5}`, and
`\label{NCDIM}`) of Ayman Badawi, *On the $m$-graph of a finite Abelian Group* (`arXiv:2601.10830`).

## Main declarations

* `\label{T5}`: `AddCommGroup.not_isAddCyclic_pi_zmod`, `AddCommGroup.connected_mGraph_pi_zmod`,
  `AddCommGroup.degree_mGraph_pi_zmod_zero`, `AddCommGroup.degree_mGraph_pi_zmod_of_not_dvd`,
  `AddCommGroup.degree_mGraph_pi_zmod_of_dvd`,
  `AddCommGroup.card_degree_eq_succ_prod_pi_zmod`, `AddCommGroup.card_degree_eq_one_pi_zmod`,
  `AddCommGroup.isTree_mGraph_pi_zmod`, `AddCommGroup.t5_counterexample_zmod_4_4_2`,
  `AddCommGroup.t5_nonexistent_q_zmod_4_8_72`.
* `\label{r1}`: `AddCommGroup.one_lt_card_and_not_prime_of_not_isAddCyclic`,
  `AddCommGroup.two_le_length_invariantFactors_of_not_isAddCyclic`,
  `AddCommGroup.IsInvariantFactorChain.gcd_ne_one`,
  `AddCommGroup.exists_invariantFactors_chain_of_not_isAddCyclic`.
* `\label{TNCiso}`: `AddCommGroup.mGraph_iso_gcd_and_prodMGraph`,
  `AddCommGroup.tnciso_counterexample_zmod_2_6_4`.
* `\label{L3}`: `Nat.gcd_dvd_gcd_and_powNilIndex_le`.
* `(d_1, \dots, d_r)-PG` connectedness & tree structure: `AddCommGroup.connected_prodMGraph`,
  `AddCommGroup.isTree_prodMGraph`.
* `\label{NCDIM}`: `AddCommGroup.diam_prodMGraph`, `AddCommGroup.diam_mGraph_noncyclic`,
  `AddCommGroup.ncdim_counterexample_zmod_2_6_2`, `AddCommGroup.ncdim_part1_sum_counterexample`.

## Source correspondence (`Badawi_m_graph_finite_abelian_group.tex`)

* `\label{T5}`: `AddCommGroup.not_isAddCyclic_pi_zmod`, `AddCommGroup.connected_mGraph_pi_zmod`,
  `AddCommGroup.degree_mGraph_pi_zmod_zero`, `AddCommGroup.degree_mGraph_pi_zmod_of_not_dvd`,
  `AddCommGroup.degree_mGraph_pi_zmod_of_dvd`, `AddCommGroup.card_degree_eq_succ_prod_pi_zmod`,
  `AddCommGroup.card_degree_eq_one_pi_zmod`, `AddCommGroup.isTree_mGraph_pi_zmod`.
* Section 4 Definition (`(d_1, \dots, d_i)-PG` connected): `AddCommGroup.connected_prodMGraph`,
  `AddCommGroup.isTree_prodMGraph`.
* `\label{r1}`: `AddCommGroup.exists_invariantFactors_chain_of_not_isAddCyclic`.
* `\label{TNCiso}`: `AddCommGroup.mGraph_iso_gcd_and_prodMGraph`.
* `\label{L3}`: `Nat.gcd_dvd_gcd_and_powNilIndex_le`.
* `\label{NCDIM}`: `AddCommGroup.diam_prodMGraph`, `AddCommGroup.diam_mGraph_noncyclic`.

## Formalization notes

* In `\label{T5}`, `n_j = q_j k d_j` contains a spurious factor `k = gcd(n, m)`; the true relation
  is `n_j = q_j d_j` (`d_j = gcd(m, n_j)`). On `ZMod 4 × ZMod 4` (`m = 2`), `n_j = q_j k d_j` gives
  `q_1 = q_2 = 1` (predicting `0` degree-`5` and `15` degree-`1` vertices vs. actual `3` and `12`;
  `AddCommGroup.t5_counterexample_zmod_4_4_2`); on `n = ![4, 8, 72]` (`m = 6`), `k * d_0 = 12 ∤ 4`
  (`AddCommGroup.t5_nonexistent_q_zmod_4_8_72`).
* Both `\label{TNCiso}` and `\label{NCDIM}` reverse the prime condition ("every prime of `m`
  divides `n`" instead of "every prime of `n` divides `m`"). On `ZMod 2 × ZMod 6`, `m = 4` obeys
  the reversed condition while `4-G` has max degree `3` vs. `4` at `(0, 2)` in `![2, 2]-PG`
  (`AddCommGroup.tnciso_counterexample_zmod_2_6_4`), and `m = 2` obeys it while `6 ∤ 2 ^ w` and
  `2-G` is disconnected (`AddCommGroup.ncdim_counterexample_zmod_2_6_2`). `\label{TNCiso}` also
  writes `n_j` for `m_j` and invokes `\label{Tciso}`'s ill-defined formula, repaired via
  `ZMod.exists_equiv_nsmul_gcd_comm`.
* In `\label{NCDIM}`(1), when `w_{i-1} < w_i` and `diam(d_i-G(Z_{m_i})) = 2 w_i`, `diam = w_{i-1}
  + w_i` fails (e.g. `ZMod 3 × ZMod 9`, `m = 3`: `w_1 = 1, w_2 = 2`, `diam = 4 ≠ 3`;
  `AddCommGroup.ncdim_part1_sum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2601_10830

namespace AddCommGroup

open _root_.AddCommGroup

/-! ### Degrees, vertex counts, and tree structure on cyclic products -/

private lemma prod_fin_getElem : ∀ l : List ℕ, (∏ i : Fin l.length, l[i]) = l.prod
  | [] => by simp
  | a :: rest => by dsimp only [List.length_cons]; rw [List.prod_cons, Fin.prod_univ_succ]; simp

private lemma one_lt_of_pairwise_gcd_ne_one {r : ℕ} (hr : 2 ≤ r) {n : Fin r → ℕ}
    [∀ j, NeZero (n j)] (hgcd : ∀ e j : Fin r, e ≠ j → Nat.gcd (n e) (n j) ≠ 1) (j : Fin r) :
    1 < n j := by
  let e : Fin r := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hej : e ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h
    by_cases hj0 : j.1 = 0 <;> [ (simp only [e, hj0, ↓reduceIte] at hv; omega);
      (simp only [e, hj0, ↓reduceIte] at hv; exact hj0 hv.symm) ]
  have hg := hgcd e j hej; have hpos := NeZero.pos (n j)
  by_contra hle; have hj1 : n j = 1 := by omega
  rw [hj1, Nat.gcd_one_right] at hg; exact hg rfl

private lemma two_le_gcd_of_dvd_prod {r : ℕ} {n : Fin r → ℕ} [∀ j, NeZero (n j)]
    (hn1 : ∀ j, 1 < n j) {m : ℕ} (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m)
    (j : Fin r) : 2 ≤ Nat.gcd m (n j) := by
  let p := (n j).minFac
  have hp := Nat.minFac_prime (hn1 j).ne'; have hpn := Nat.minFac_dvd (n j)
  have hpm := hprime p hp (hpn.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
  exact hp.two_le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (NeZero.pos (n j)))
    (Nat.dvd_gcd hpm hpn))

private lemma card_filter_pi_zmod_iff {r : ℕ} (n : Fin r → ℕ) [∀ j, NeZero (n j)]
    (P : ∀ j : Fin r, ZMod (n j) → Prop)
    [DecidablePred (fun a : ∀ j : Fin r, ZMod (n j) ↦ ∀ j, P j (a j))] :
    (Finset.univ.filter fun a : ∀ j : Fin r, ZMod (n j) ↦ ∀ j, P j (a j)).card =
      ∏ j : Fin r, Nat.card {x : ZMod (n j) // P j x} := by
  classical
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_pi]
  exact Nat.card_congr
    { toFun := fun a j ↦ ⟨a.1 j, (Finset.mem_filter.mp a.2).2 j⟩
      invFun := fun f ↦ ⟨fun j ↦ (f j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j ↦ (f j).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }

private lemma card_filter_pi_zmod_nsmul_eq {r : ℕ} (n : Fin r → ℕ) [∀ j, NeZero (n j)]
    (m : ℕ) {a : ∀ j : Fin r, ZMod (n j)} (hdvd : ∀ j, Nat.gcd m (n j) ∣ (a j).val) :
    (Finset.univ.filter fun x : ∀ j : Fin r, ZMod (n j) ↦ m • x = a).card =
      ∏ j : Fin r, Nat.gcd m (n j) := by
  classical
  have heq : Finset.univ.filter (fun x : ∀ j : Fin r, ZMod (n j) ↦ m • x = a) =
      Finset.univ.filter (fun x : ∀ j : Fin r, ZMod (n j) ↦
        ∀ j, (m : ZMod (n j)) * x j = a j) := by ext x; simp [funext_iff, nsmul_eq_mul]
  rw [heq, card_filter_pi_zmod_iff n (fun j x ↦ (m : ZMod (n j)) * x = a j)]
  exact Finset.prod_congr rfl fun j _ ↦ ZMod.natCard_mul_eq (NeZero.pos (n j)) (hdvd j)

private lemma card_filter_pi_zmod_dvd_val {r : ℕ} (n d : Fin r → ℕ) [∀ j, NeZero (n j)]
    (hd_pos : ∀ j, 0 < d j) (hd_dvd : ∀ j, d j ∣ n j) :
    (Finset.univ.filter (fun a : ∀ j : Fin r, ZMod (n j) ↦ ∀ j, d j ∣ (a j).val)).card =
      ∏ j : Fin r, n j / d j := by
  classical
  rw [card_filter_pi_zmod_iff n (fun j x ↦ d j ∣ x.val)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (n j / d j)]
  have hmul : ∀ i : Fin (n j / d j), i.1 * d j < n j := fun i ↦ by
    have hi := i.2; rw [Nat.lt_div_iff_mul_lt' (hd_dvd j), mul_comm] at hi; exact hi
  exact Fintype.card_congr
    { toFun := fun (x : {x : ZMod (n j) // d j ∣ x.val}) ↦ (⟨x.1.val / d j, by
        rw [Nat.div_lt_iff_lt_mul (hd_pos j), mul_comm, Nat.mul_div_cancel' (hd_dvd j)]
        exact x.1.val_lt⟩ : Fin (n j / d j))
      invFun := fun i ↦ ⟨((i.1 * d j : ℕ) : ZMod (n j)), by
        rw [_root_.ZMod.val_natCast, Nat.mod_eq_of_lt (hmul i)]; exact dvd_mul_left (d j) i.1⟩
      left_inv := fun x ↦ Subtype.ext (_root_.ZMod.val_injective (n j) (by
        have hlt : x.1.val / d j * d j < n j := (Nat.div_mul_cancel x.2).symm ▸ x.1.val_lt
        dsimp only; rw [_root_.ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.div_mul_cancel x.2]))
      right_inv := fun i ↦ Fin.ext (by
        dsimp only
        rw [_root_.ZMod.val_natCast, Nat.mod_eq_of_lt (hmul i), Nat.mul_div_cancel _ (hd_pos j)]) }

private lemma card_pi_zmod {r : ℕ} (n : Fin r → ℕ) :
    Nat.card (∀ j : Fin r, ZMod (n j)) = ∏ j : Fin r, n j := by
  rw [Nat.card_pi]; exact Finset.prod_congr rfl fun j _ ↦ Nat.card_zmod (n j)

private lemma nsmul_sq_ne_self_pi_zmod {r : ℕ} {n : Fin r → ℕ} {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) {a : ∀ j : Fin r, ZMod (n j)}
    (ha : a ≠ 0) : m • (m • a) ≠ a := by
  rw [← mul_smul, ← sq]; refine AddGroup.nsmul_ne_self_of_forall_prime_dvd ?_ ha
  rw [card_pi_zmod n]; exact fun p hp hpn ↦ (hprime p hp hpn).trans (dvd_pow_self m two_ne_zero)

/-- If `r ≥ 2` and the moduli `n j` have pairwise nontrivial greatest common divisors, then
`∀ j : Fin r, ZMod (n j)` is not cyclic. -/
theorem not_isAddCyclic_pi_zmod {r : ℕ} (hr : 2 ≤ r) {n : Fin r → ℕ}
    (hgcd : ∀ e j : Fin r, e ≠ j → Nat.gcd (n e) (n j) ≠ 1) :
    ¬ IsAddCyclic (∀ j : Fin r, ZMod (n j)) := by
  intro hcyc
  let e₀ : Fin r := ⟨0, by omega⟩; let e₁ : Fin r := ⟨1, by omega⟩
  have h01 : e₀ ≠ e₁ := by simp [e₀, e₁]
  let p := (Nat.gcd (n e₀) (n e₁)).minFac
  have hp : p.Prime := Nat.minFac_prime (hgcd e₀ e₁ h01)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : p ∣ n e₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hp1 : p ∣ n e₁ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  let π : (∀ j : Fin r, ZMod (n j)) →+ ZMod p × ZMod p :=
    { toFun := fun f ↦
        (_root_.ZMod.castHom hp0 (ZMod p) (f e₀), _root_.ZMod.castHom hp1 (ZMod p) (f e₁))
      map_zero' := by simp
      map_add' := fun f g ↦ by simp only [Pi.add_apply, map_add, Prod.mk_add_mk] }
  have hπ_surj : Function.Surjective π := fun ⟨a, b⟩ ↦ by
    obtain ⟨xa, hxa⟩ := _root_.ZMod.castHom_surjective hp0 a
    obtain ⟨xb, hxb⟩ := _root_.ZMod.castHom_surjective hp1 b
    refine ⟨Function.update (Function.update 0 e₀ xa) e₁ xb, Prod.ext ?_ ?_⟩
    · dsimp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Function.update_of_ne h01, Function.update_self, hxa]
    · dsimp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [Function.update_self, hxb]
  have hexp_eq := (isAddCyclic_of_surjective π hπ_surj).exponent_eq_card
  have hexp_dvd : AddMonoid.exponent (ZMod p × ZMod p) ∣ p :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr fun ⟨x, y⟩ ↦ by ext1 <;> simp [nsmul_eq_mul]
  have hle : Nat.card (ZMod p × ZMod p) ≤ p := hexp_eq ▸ Nat.le_of_dvd hp.pos hexp_dvd
  rw [Nat.card_prod, Nat.card_zmod] at hle
  have hp2 := hp.two_le; nlinarith

/-- If every prime dividing `∏ j, n j` divides `m`, then `m-G(∀ j : Fin r, ZMod (n j))` is
connected. -/
theorem connected_mGraph_pi_zmod {r : ℕ} {n : Fin r → ℕ} [∀ j, NeZero (n j)] {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).Connected := by
  rw [AddGroup.connected_mGraph_iff_forall_prime_dvd, card_pi_zmod]; exact hprime

/-- In `m-G(∀ j : Fin r, ZMod (n j))`, `deg(0) = (∏ j, Nat.gcd m (n j)) - 1` and
`2 ^ r - 1 ≤ deg(0)`. -/
theorem degree_mGraph_pi_zmod_zero {r : ℕ} (hr : 2 ≤ r) {n : Fin r → ℕ} [∀ j, NeZero (n j)]
    (hgcd : ∀ e j : Fin r, e ≠ j → Nat.gcd (n e) (n j) ≠ 1) {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).degree 0 =
        (∏ j : Fin r, Nat.gcd m (n j)) - 1 ∧
      2 ^ r - 1 ≤ (∏ j : Fin r, Nat.gcd m (n j)) - 1 := by
  have hd2 := two_le_gcd_of_dvd_prod (one_lt_of_pairwise_gcd_ne_one hr hgcd) hprime
  let S : Finset (∀ j : Fin r, ZMod (n j)) := Finset.univ.filter fun x ↦ m • x = 0
  have hN : (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).neighborFinset 0 = S.erase 0 := by
    ext v; simp only [_root_.SimpleGraph.mem_neighborFinset, AddGroup.mGraph_zero_adj,
      Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hN,
    Finset.card_erase_of_mem (by simp [S]),
    card_filter_pi_zmod_nsmul_eq n m (a := 0) (fun _ ↦ by simp)]
  refine ⟨rfl, Nat.sub_le_sub_right ?_ 1⟩
  calc 2 ^ r = ∏ _j : Fin r, 2 := by simp
    _ ≤ ∏ j : Fin r, Nat.gcd m (n j) := Finset.prod_le_prod fun j _ ↦ hd2 j

/-- If `Nat.gcd m (n j) ∤ (a j).val` for some `j`, then `a` has degree `1` in
`m-G(∀ j : Fin r, ZMod (n j))`. -/
theorem degree_mGraph_pi_zmod_of_not_dvd {r : ℕ} {n : Fin r → ℕ} [∀ j, NeZero (n j)] {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m)
    {a : ∀ j : Fin r, ZMod (n j)} {j : Fin r} (hndvd : ¬ Nat.gcd m (n j) ∣ (a j).val) :
    (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).degree a = 1 := by
  have ha0 : a ≠ 0 := fun h ↦ hndvd (by subst h; simp)
  have hfix : m • a ≠ a := AddGroup.nsmul_ne_self_of_forall_prime_dvd (by rwa [card_pi_zmod]) ha0
  have hno : ∀ x : ∀ j : Fin r, ZMod (n j), m • x ≠ a := fun x hx ↦ hndvd
    ((ZMod.exists_mul_eq_iff m (n j) (a j)).mp ⟨x j, by rw [← nsmul_eq_mul]; exact congrFun hx j⟩)
  have hN : (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).neighborFinset a = {m • a} := by
    ext v; simp only [_root_.SimpleGraph.mem_neighborFinset, AddGroup.mGraph_adj,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | hv⟩
      · rfl
      · exact absurd hv (hno v)
    · rintro rfl; exact ⟨hfix.symm, Or.inl rfl⟩
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_singleton]

/-- If `a ≠ 0` and `Nat.gcd m (n j) ∣ (a j).val` for every `j`, then
`deg(a) = (∏ j, Nat.gcd m (n j)) + 1`. -/
theorem degree_mGraph_pi_zmod_of_dvd {r : ℕ} {n : Fin r → ℕ} [∀ j, NeZero (n j)] {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m)
    {a : ∀ j : Fin r, ZMod (n j)} (ha : a ≠ 0) (hdvd : ∀ j, Nat.gcd m (n j) ∣ (a j).val) :
    (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).degree a =
      (∏ j : Fin r, Nat.gcd m (n j)) + 1 := by
  have hfix : m • a ≠ a := AddGroup.nsmul_ne_self_of_forall_prime_dvd (by rwa [card_pi_zmod]) ha
  have hsq : m • (m • a) ≠ a := nsmul_sq_ne_self_pi_zmod hprime ha
  let S : Finset (∀ j : Fin r, ZMod (n j)) := Finset.univ.filter fun x ↦ m • x = a
  have hnot_mem : m • a ∉ S := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]; exact hsq
  have hN : (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).neighborFinset a = insert (m • a) S := by
    ext v; simp only [_root_.SimpleGraph.mem_neighborFinset, AddGroup.mGraph_adj, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨_, rfl | hv⟩
      · exact Or.inl rfl
      · exact Or.inr hv
    · rintro (rfl | hv)
      · exact ⟨hfix.symm, Or.inl rfl⟩
      · exact ⟨fun he ↦ hfix (he ▸ hv), Or.inr hv⟩
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_insert_of_notMem hnot_mem,
    card_filter_pi_zmod_nsmul_eq n m hdvd]

/-- Repaired count (`n_j = q_j d_j`) of vertices of degree `(∏ j, d j) + 1`:
equals `(∏ j, n j / d j) - 1`. -/
theorem card_degree_eq_succ_prod_pi_zmod {r : ℕ} (hr : 2 ≤ r) {n : Fin r → ℕ}
    [∀ j, NeZero (n j)] (hgcd : ∀ e j : Fin r, e ≠ j → Nat.gcd (n e) (n j) ≠ 1) {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    (Finset.univ.filter (fun a : ∀ j : Fin r, ZMod (n j) ↦
      (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).degree a =
        (∏ j : Fin r, Nat.gcd m (n j)) + 1)).card =
      (∏ j : Fin r, n j / Nat.gcd m (n j)) - 1 := by
  have hd2 := two_le_gcd_of_dvd_prod (one_lt_of_pairwise_gcd_ne_one hr hgcd) hprime
  have hd_pos : ∀ j, 0 < Nat.gcd m (n j) := fun j ↦ lt_of_lt_of_le zero_lt_two (hd2 j)
  have hd_prod : 1 ≤ ∏ j : Fin r, Nat.gcd m (n j) :=
    Finset.one_le_prod fun j _ ↦ by have := hd2 j; omega
  have hdeg0 := (degree_mGraph_pi_zmod_zero hr hgcd hprime).1
  let L : Finset (∀ j : Fin r, ZMod (n j)) :=
    Finset.univ.filter fun a ↦ ∀ j, Nat.gcd m (n j) ∣ (a j).val
  have hfilter : Finset.univ.filter (fun a : ∀ j : Fin r, ZMod (n j) ↦
      (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).degree a =
        (∏ j : Fin r, Nat.gcd m (n j)) + 1) = L.erase 0 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, L]
    refine ⟨fun hdeg ↦ ?_, fun ⟨ha0, hdvd⟩ ↦ degree_mGraph_pi_zmod_of_dvd hprime ha0 hdvd⟩
    have ha0 : a ≠ 0 := fun h0 ↦ by subst h0; rw [hdeg0] at hdeg; omega
    refine ⟨ha0, fun j ↦ ?_⟩
    by_contra hndvd; rw [degree_mGraph_pi_zmod_of_not_dvd hprime hndvd] at hdeg; omega
  rw [hfilter, Finset.card_erase_of_mem (by simp [L]),
    card_filter_pi_zmod_dvd_val n (fun j ↦ Nat.gcd m (n j)) hd_pos
      fun j ↦ Nat.gcd_dvd_right m (n j)]

/-- Repaired count (`n_j = q_j d_j`) of degree-`1` vertices: equals
`∏ j, n j - ∏ j, n j / d j`. -/
theorem card_degree_eq_one_pi_zmod {r : ℕ} (hr : 2 ≤ r) {n : Fin r → ℕ} [∀ j, NeZero (n j)]
    (hgcd : ∀ e j : Fin r, e ≠ j → Nat.gcd (n e) (n j) ≠ 1) {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    (Finset.univ.filter (fun a : ∀ j : Fin r, ZMod (n j) ↦
      (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).degree a = 1)).card =
      (∏ j : Fin r, n j) - (∏ j : Fin r, n j / Nat.gcd m (n j)) := by
  classical
  have hd2 := two_le_gcd_of_dvd_prod (one_lt_of_pairwise_gcd_ne_one hr hgcd) hprime
  have hd_pos : ∀ j, 0 < Nat.gcd m (n j) := fun j ↦ lt_of_lt_of_le zero_lt_two (hd2 j)
  obtain ⟨hdeg0, h2r⟩ := degree_mGraph_pi_zmod_zero hr hgcd hprime
  have h4_le : 4 ≤ ∏ j : Fin r, Nat.gcd m (n j) := by
    have hp : 4 ≤ 2 ^ r := calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := _root_.Nat.pow_le_pow_right (by decide) hr
    omega
  let L : Finset (∀ j : Fin r, ZMod (n j)) :=
    Finset.univ.filter fun a ↦ ∀ j, Nat.gcd m (n j) ∣ (a j).val
  have hfilter : Finset.univ.filter (fun a : ∀ j : Fin r, ZMod (n j) ↦
      (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).degree a = 1) = Finset.univ \ L := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, L]
    constructor
    · intro hdeg hdvd; by_cases ha0 : a = 0
      · subst ha0; rw [hdeg0] at hdeg; omega
      · rw [degree_mGraph_pi_zmod_of_dvd hprime ha0 hdvd] at hdeg; omega
    · intro hndvd; push Not at hndvd; obtain ⟨j, hj⟩ := hndvd
      exact degree_mGraph_pi_zmod_of_not_dvd hprime hj
  rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ,
    Fintype.card_pi]; simp only [_root_.ZMod.card]
  rw [card_filter_pi_zmod_dvd_val n (fun j ↦ Nat.gcd m (n j)) hd_pos
    fun j ↦ Nat.gcd_dvd_right m (n j)]

/-- `m-G(∀ j : Fin r, ZMod (n j))` is a tree when every prime dividing `∏ j, n j` divides `m`. -/
theorem isTree_mGraph_pi_zmod {r : ℕ} {n : Fin r → ℕ} [∀ j, NeZero (n j)] {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).IsTree :=
  AddGroup.isTree_mGraph_of_connected (connected_mGraph_pi_zmod hprime)

/-- Counterexample for the extra `k` factor in `n_j = q_j k d_j`: on `ZMod 4 × ZMod 4`
with `m = 2`, `Nat.gcd 4 4 ≠ 1`, every prime dividing `4 * 4` divides `2`, `k = gcd(2, 16) = 2`,
and `d₁ = d₂ = 2`, so literal `n_j = q_j k d_j` gives `q₁ = q₂ = 1` (predicting `0` degree-`5`
and `15` degree-`1` vertices vs. actual `3` and `12`). -/
theorem t5_counterexample_zmod_4_4_2 :
    Nat.gcd 4 4 ≠ 1 ∧ (∀ p : ℕ, p.Prime → p ∣ 4 * 4 → p ∣ 2) ∧
      Nat.gcd 2 (4 * 4) = 2 ∧ Nat.gcd 2 4 = 2 ∧
      (4 = 1 * Nat.gcd 2 (4 * 4) * Nat.gcd 2 4 ∧ 1 * 1 - 1 = 0 ∧ 16 - 1 * 1 = 15) ∧
      (Finset.univ.filter (fun a : ZMod 4 × ZMod 4 ↦
        (AddGroup.mGraph (ZMod 4 × ZMod 4) 2).degree a = 5)).card = 3 ∧
      (Finset.univ.filter (fun a : ZMod 4 × ZMod 4 ↦
        (AddGroup.mGraph (ZMod 4 × ZMod 4) 2).degree a = 1)).card = 12 ∧
      ¬ IsAddCyclic (ZMod 4 × ZMod 4) ∧ Nat.card (ZMod 4 × ZMod 4) = 16 := by
  have hp16 : ∀ p : ℕ, p.Prime → p ∣ 4 * 4 → p ∣ 2 := fun p hp h16 ↦
    hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by exact h16)
  have hnc : ¬ IsAddCyclic (ZMod 4 × ZMod 4) := by
    rw [isAddCyclic_iff_length_invariantFactors_le_one,
      invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide)]
    decide
  have hcard : Nat.card (ZMod 4 × ZMod 4) = 16 := by
    rw [Nat.card_prod, Nat.card_zmod]
  exact ⟨by decide, hp16, by decide, by decide, ⟨by decide, by decide, by decide⟩,
    by decide, by decide, hnc, hcard⟩

/-- Counterexample for `n_j = q_j k d_j`: for `n = ![4, 8, 72]` and `m = 6`, all pairwise
`gcd`s are `≠ 1`, every prime dividing `∏ j, n j` divides `6`, `k = gcd(6, 4 * 8 * 72) = 6`, and
`d 0 = gcd(6, 4) = 2`, so `k * d 0 = 12 ∤ 4 = n 0`. -/
theorem t5_nonexistent_q_zmod_4_8_72 :
    (∀ e j : Fin 3, e ≠ j → Nat.gcd (![4, 8, 72] e) (![4, 8, 72] j) ≠ 1) ∧
      (∀ p : ℕ, p.Prime → p ∣ 4 * 8 * 72 → p ∣ 6) ∧
      Nat.gcd 6 (4 * 8 * 72) = 6 ∧ Nat.gcd 6 4 = 2 ∧
      ¬ ∃ q₀ : ℕ, 4 = q₀ * (Nat.gcd 6 (4 * 8 * 72) * Nat.gcd 6 4) := by
  have hgcd : ∀ e j : Fin 3, e ≠ j → Nat.gcd (![4, 8, 72] e) (![4, 8, 72] j) ≠ 1 :=
    fun e j hne ↦ by fin_cases e <;> fin_cases j <;> simp_all
  have hp : ∀ p : ℕ, p.Prime → p ∣ 4 * 8 * 72 → p ∣ 6 := fun p hpr h ↦ by
    rcases hpr.dvd_mul.mp h with hp32 | hp72
    · exact (hpr.dvd_of_dvd_pow (show p ∣ 2 ^ 5 by exact hp32)).trans (by decide)
    · have hle : p ≤ 72 := Nat.le_of_dvd (by decide) hp72
      interval_cases p <;> first | (exfalso; revert hpr hp72; decide) | decide
  refine ⟨hgcd, hp, by decide, by decide, ?_⟩; rintro ⟨q₀, hq⟩
  rw [show Nat.gcd 6 (4 * 8 * 72) = 6 from by decide,
    show Nat.gcd 6 4 = 2 from by decide] at hq; omega

/-! ### Invariant-factor chain of a finite non-cyclic abelian group -/

/-- Every finite non-cyclic abelian group `H` has non-prime order `1 < Nat.card H`. -/
theorem one_lt_card_and_not_prime_of_not_isAddCyclic {H : Type*} [AddCommGroup H] [Finite H]
    (hnc : ¬ IsAddCyclic H) : 1 < Nat.card H ∧ ¬ Nat.Prime (Nat.card H) := by
  refine ⟨?_, ?_⟩
  · by_contra hle; have hpos : 0 < Nat.card H := Nat.card_pos
    have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by omega)).1; exact hnc inferInstance
  · intro hp; exact hnc (isAddCyclic_of_prime_card (hp := ⟨hp⟩) rfl)

/-- Every finite non-cyclic abelian group has at least two canonical invariant factors. -/
theorem two_le_length_invariantFactors_of_not_isAddCyclic {H : Type*} [AddCommGroup H] [Finite H]
    (hnc : ¬ IsAddCyclic H) : 2 ≤ (invariantFactors H).length := by
  by_contra hlt; exact hnc (isAddCyclic_iff_length_invariantFactors_le_one.mpr (by omega))

/-- Entries of a nonempty invariant-factor chain of length at least `2` have nontrivial
greatest common divisor. -/
theorem IsInvariantFactorChain.gcd_ne_one {l : List ℕ} (hl : IsInvariantFactorChain l)
    (hlen : 2 ≤ l.length) (e j : Fin l.length) : Nat.gcd l[e] l[j] ≠ 1 := by
  let i₀ : Fin l.length := ⟨0, by omega⟩
  have h1 : 1 < l[i₀] := hl.one_lt (List.getElem_mem i₀.2)
  have hdvd : l[i₀] ∣ Nat.gcd l[e] l[j] :=
    Nat.dvd_gcd (hl.dvd_of_le (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      (hl.dvd_of_le (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left l[j] (hl.pos (List.getElem_mem e.2))) hdvd
  change l[i₀] ≤ Nat.gcd l[e] l[j] at hle; omega

/-- Every finite non-cyclic abelian group `H` decomposes as a product
`∀ j : Fin l.length, ZMod l[j]` along an invariant-factor chain `l` of length `≥ 2` with
`l.prod = Nat.card H` and pairwise non-coprime entries. -/
theorem exists_invariantFactors_chain_of_not_isAddCyclic {H : Type*} [AddCommGroup H] [Finite H]
    (hnc : ¬ IsAddCyclic H) :
    ∃ l : List ℕ, 2 ≤ l.length ∧ IsInvariantFactorChain l ∧ l.prod = Nat.card H ∧
      (∀ e j : Fin l.length, e ≠ j → Nat.gcd l[e] l[j] ≠ 1) ∧
      Nonempty (H ≃+ ∀ j : Fin l.length, ZMod l[j]) := by
  let l := invariantFactors H; have hlen := two_le_length_invariantFactors_of_not_isAddCyclic hnc
  have hl := isInvariantFactorChain_invariantFactors H
  exact ⟨l, hlen, hl, prod_invariantFactors H,
    fun e j _ ↦ IsInvariantFactorChain.gcd_ne_one hl hlen e j,
    nonempty_addEquiv_invariantFactors H⟩

/-! ### Connectedness isomorphisms to `k-G(H)` and `prodMGraph` -/

private lemma mGraph_pi_zmod_iso_prodMGraph {r : ℕ} {n : Fin r → ℕ} (hn_pos : ∀ j, 0 < n j)
    {m : ℕ} (hm_pos : 0 < m) (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    Nonempty (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m ≃g
      prodMGraph n (fun j ↦ Nat.gcd m (n j))) := by
  have hex : ∀ j : Fin r, ∃ e : ZMod (n j) ≃ ZMod (n j),
      e 0 = 0 ∧ ∀ x : ZMod (n j), e (Nat.gcd m (n j) • x) = m • e x := fun j ↦
    ZMod.exists_equiv_nsmul_gcd_comm hm_pos (hn_pos j)
      (fun p hp hpn ↦ hprime p hp (hpn.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))))
  let Φ : (∀ j : Fin r, ZMod (n j)) ≃ (∀ j : Fin r, ZMod (n j)) :=
    Equiv.piCongrRight fun j ↦ (hex j).choose
  have hΦ : ∀ x : ∀ j : Fin r, ZMod (n j), Φ (fun j ↦ Nat.gcd m (n j) • x j) = m • Φ x :=
    fun x ↦ funext fun j ↦ (hex j).choose_spec.2 (x j)
  have iso : prodMGraph n (fun j ↦ Nat.gcd m (n j)) ≃g
      AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m := by
    rw [prodMGraph_def, AddGroup.mGraph_def]; exact SimpleGraph.Equiv.orbitGraphIso Φ hΦ
  exact ⟨iso.symm⟩

/-- Repaired connectedness isomorphism: for a finite non-cyclic abelian group `H` with invariant
factors `l = invariantFactors H`, if `1 < m` and every prime dividing `Nat.card H` divides `m`,
then letting `d j := Nat.gcd m l[j]` and `k := Nat.gcd m (Nat.card H)`, we have `2 ≤ l.length`,
`d j = Nat.gcd k l[j]`, and graph isomorphisms `m-G(H) ≃g k-G(H) ≃g prodMGraph l d`. -/
theorem mGraph_iso_gcd_and_prodMGraph {H : Type*} [AddCommGroup H] [Finite H]
    (hnc : ¬ IsAddCyclic H) {m : ℕ} (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∣ m) :
    let l := invariantFactors H
    let d : Fin l.length → ℕ := fun j ↦ Nat.gcd m l[j]
    let k := Nat.gcd m (Nat.card H)
    2 ≤ l.length ∧
      (∀ j : Fin l.length, d j = Nat.gcd k l[j]) ∧
      Nonempty (AddGroup.mGraph H m ≃g AddGroup.mGraph H k) ∧
      Nonempty (AddGroup.mGraph H m ≃g prodMGraph (fun j : Fin l.length ↦ l[j]) d) ∧
      Nonempty (AddGroup.mGraph H k ≃g prodMGraph (fun j : Fin l.length ↦ l[j]) d) := by
  let l := invariantFactors H; let d : Fin l.length → ℕ := fun j ↦ Nat.gcd m l[j]
  let k := Nat.gcd m (Nat.card H)
  have hlen := two_le_length_invariantFactors_of_not_isAddCyclic hnc
  have hl := isInvariantFactorChain_invariantFactors H; have hprod := prod_invariantFactors H
  have hprod_fin : (∏ j : Fin l.length, l[j]) = Nat.card H := by rw [prod_fin_getElem l, hprod]
  have hd_eq : ∀ j : Fin l.length, d j = Nat.gcd k l[j] := fun j ↦ by
    have hj_dvd : l[j] ∣ Nat.card H := hprod ▸ List.dvd_prod (List.getElem_mem j.2)
    change Nat.gcd m l[j] = Nat.gcd (Nat.gcd m (Nat.card H)) l[j]
    rw [Nat.gcd_assoc, Nat.gcd_eq_right hj_dvd]
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors H
  have hl_pos : ∀ j : Fin l.length, 0 < l[j] := fun j ↦ hl.pos (List.getElem_mem j.2)
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right m
    (zero_lt_one.trans (one_lt_card_and_not_prime_of_not_isAddCyclic hnc).1)
  have hprime_m : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin l.length, l[j]) → p ∣ m := by rwa [hprod_fin]
  have hprime_k : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin l.length, l[j]) → p ∣ k := fun p hp hpd ↦ by
    rw [hprod_fin] at hpd; exact Nat.dvd_gcd (hprime p hp hpd) hpd
  obtain ⟨iso_m⟩ := mGraph_pi_zmod_iso_prodMGraph hl_pos (zero_lt_one.trans hm) hprime_m
  obtain ⟨iso_k_raw⟩ := mGraph_pi_zmod_iso_prodMGraph hl_pos hk_pos hprime_k
  have hd_fun : (fun j : Fin l.length ↦ Nat.gcd k l[j]) = d := funext fun j ↦ (hd_eq j).symm
  have iso_k_pi : AddGroup.mGraph (∀ j : Fin l.length, ZMod l[j]) k ≃g
      prodMGraph (fun j : Fin l.length ↦ l[j]) d := by simpa only [hd_fun] using iso_k_raw
  have iso_Hm := (AddGroup.AddEquiv.mGraphIso e m).trans iso_m
  have iso_Hk := (AddGroup.AddEquiv.mGraphIso e k).trans iso_k_pi
  exact ⟨hlen, hd_eq, ⟨iso_Hm.trans iso_Hk.symm⟩, ⟨iso_Hm⟩, ⟨iso_Hk⟩⟩

/-- Counterexample for the reversed prime condition: on `ZMod 2 × ZMod 6` (`n = 12`),
`m = 4` satisfies `∀ p, p.Prime → p ∣ 4 → p ∣ 12` and has `d = ![2, 2]`, yet every vertex of
`4-G(ZMod 2 × ZMod 6)` has degree `≤ 3`, whereas `(0, 2)` in `prodMGraph ![2, 6] ![2, 2]` has `4`
neighbors, so the two graphs are not isomorphic. -/
theorem tnciso_counterexample_zmod_2_6_4 :
    Nat.card (ZMod 2 × ZMod 6) = 12 ∧ ¬ IsAddCyclic (ZMod 2 × ZMod 6) ∧
      (∀ p : ℕ, p.Prime → p ∣ 4 → p ∣ 12) ∧ Nat.gcd 4 2 = 2 ∧ Nat.gcd 4 6 = 2 ∧
      (∀ v : ZMod 2 × ZMod 6, (AddGroup.mGraph (ZMod 2 × ZMod 6) 4).degree v ≤ 3) ∧
      ((prodMGraph ![2, 6] ![2, 2]).neighborSet
        ((prodMGraphFinTwoIso 2 6 2 2).symm (0, 2))).ncard = 4 ∧
      IsEmpty (AddGroup.mGraph (ZMod 2 × ZMod 6) 4 ≃g prodMGraph ![2, 6] ![2, 2]) := by
  have hcard : Nat.card (ZMod 2 × ZMod 6) = 12 := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hnc : ¬ IsAddCyclic (ZMod 2 × ZMod 6) := by
    rw [isAddCyclic_iff_length_invariantFactors_le_one,
      invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide)]; decide
  have hdeg_le : ∀ v : ZMod 2 × ZMod 6, (AddGroup.mGraph (ZMod 2 × ZMod 6) 4).degree v ≤ 3 := by
    decide
  have hne26 : ∀ j : Fin 2, NeZero (![2, 6] j) := fun j ↦ by fin_cases j <;> exact ⟨by decide⟩
  have hdeg_orb : (SimpleGraph.orbitGraph (fun x : ZMod 2 × ZMod 6 ↦
      (2 • x.1, 2 • x.2))).degree (0, 2) = 4 := by
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]; decide
  let v₀ := (prodMGraphFinTwoIso 2 6 2 2).symm (0, 2)
  have hdeg_pg : (prodMGraph ![2, 6] ![2, 2]).degree v₀ = 4 := by
    have h := (prodMGraphFinTwoIso 2 6 2 2).symm.degree_eq (0, 2); dsimp only [v₀]
    convert h.trans hdeg_orb
  have hncard_pg : ((prodMGraph ![2, 6] ![2, 2]).neighborSet v₀).ncard = 4 := by
    rwa [_root_.SimpleGraph.ncard_neighborSet]
  refine ⟨hcard, hnc, fun _ _ h ↦ h.trans (by decide), by decide, by decide, hdeg_le, hncard_pg,
    ⟨fun e ↦ ?_⟩⟩
  have hdeg := e.symm.degree_eq v₀; have hle := hdeg_le (e.symm v₀); omega

end AddCommGroup

/-! ### GCD divisibility and nilpotency-index monotonicity -/

namespace Nat

open _root_.Nat

/-- If `0 < m₁`, `0 < m₂`, `m₁ ∣ m₂`, and every prime dividing `m₂` divides `k`, then
`Nat.gcd m₁ k ∣ Nat.gcd m₂ k` and
`powNilIndex m₁ (Nat.gcd m₁ k) ≤ powNilIndex m₂ (Nat.gcd m₂ k)`. -/
theorem gcd_dvd_gcd_and_powNilIndex_le {m₁ m₂ k : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm₁₂ : m₁ ∣ m₂) (hprime : ∀ p : ℕ, p.Prime → p ∣ m₂ → p ∣ k) :
    _root_.Nat.gcd m₁ k ∣ _root_.Nat.gcd m₂ k ∧
      powNilIndex m₁ (_root_.Nat.gcd m₁ k) ≤ powNilIndex m₂ (_root_.Nat.gcd m₂ k) := by
  let d₁ := _root_.Nat.gcd m₁ k; let d₂ := _root_.Nat.gcd m₂ k
  refine ⟨_root_.Nat.dvd_gcd ((_root_.Nat.gcd_dvd_left m₁ k).trans hm₁₂)
    (_root_.Nat.gcd_dvd_right m₁ k), ?_⟩
  have hex₂ := exists_pow_dvd_of_forall_prime_dvd hm₂
    (fun p hp hpm ↦ _root_.Nat.dvd_gcd hpm (hprime p hp hpm))
  let w₂ := powNilIndex m₂ d₂
  have hw₂_pos := powNilIndex_pos hex₂; have hm₂_dvd := dvd_pow_powNilIndex hex₂
  have hd₁_pos := _root_.Nat.gcd_pos_of_pos_left k hm₁
  have hd₂_pos := _root_.Nat.gcd_pos_of_pos_left k hm₂
  refine powNilIndex_le hw₂_pos ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [_root_.Nat.gcd_zero_right]; exact dvd_pow_self m₁ (_root_.Nat.ne_of_gt hw₂_pos)
  · rw [← _root_.Nat.factorization_le_iff_dvd hm₁.ne' (pow_ne_zero w₂ hd₁_pos.ne')]; intro p
    rw [_root_.Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hp : p.Prime
    · have hfac12 := (_root_.Nat.factorization_le_iff_dvd hm₁.ne' hm₂.ne').mpr hm₁₂ p
      have hfac2 : m₂.factorization p ≤ w₂ * d₂.factorization p := by
        have h :=
          (_root_.Nat.factorization_le_iff_dvd hm₂.ne' (pow_ne_zero w₂ hd₂_pos.ne')).mpr hm₂_dvd p
        rwa [_root_.Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
      have hd₁_fac : d₁.factorization p = min (m₁.factorization p) (k.factorization p) := by
        rw [_root_.Nat.factorization_gcd hm₁.ne' hk0]; rfl
      have hd₂_fac : d₂.factorization p = min (m₂.factorization p) (k.factorization p) := by
        rw [_root_.Nat.factorization_gcd hm₂.ne' hk0]; rfl
      rw [hd₁_fac]
      by_cases hmk : m₁.factorization p ≤ k.factorization p
      · rw [min_eq_left hmk]; exact _root_.Nat.le_mul_of_pos_left _ hw₂_pos
      · push Not at hmk
        rw [min_eq_right hmk.le]; rw [hd₂_fac, min_eq_right (hmk.le.trans hfac12)] at hfac2
        exact hfac12.trans hfac2
    · have hz : m₁.factorization p = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hp (_root_.Nat.prime_of_mem_primeFactors (_root_.Nat.support_factorization m₁ ▸ h))
      rw [hz]; exact _root_.Nat.zero_le _

end Nat

/-! ### Diameter classification for product and non-cyclic abelian graphs -/

namespace AddCommGroup

open _root_.AddCommGroup

section ProdMGraphHelpers

variable {r : ℕ} {n d : Fin r → ℕ}

private lemma prodMGraph_iterate_apply (t : ℕ) (x : ∀ j : Fin r, ZMod (n j)) (j : Fin r) :
    (((fun y : ∀ j : Fin r, ZMod (n j) ↦ fun i ↦ d i • y i)^[t]) x) j =
      ((d j • ·)^[t]) (x j) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih => simp only [Function.iterate_succ_apply, ih]

private lemma zmod_iterate_eq_zero_of_orbitHit_le {m k : ℕ}
    (hreach : ∀ y : ZMod m, ∃ t : ℕ, ((k • ·)^[t]) y = 0)
    {y : ZMod m} {t : ℕ} (hle : SimpleGraph.orbitHit (k • ·) 0 hreach y ≤ t) :
    ((k • ·)^[t]) y = 0 := by
  rw [(_root_.Nat.sub_add_cancel hle).symm, Function.iterate_add_apply,
    SimpleGraph.orbitHit_iterate_eq _ 0 hreach y]
  induction (t - SimpleGraph.orbitHit (k • ·) 0 hreach y) with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', ih, smul_zero]

private lemma orbitHit_pi_eq_sup
    (hreach_j : ∀ j : Fin r, ∀ y : ZMod (n j), ∃ t : ℕ, ((d j • ·)^[t]) y = 0)
    (hreach : ∀ x : ∀ j : Fin r, ZMod (n j), ∃ t : ℕ,
      ((fun y : ∀ j : Fin r, ZMod (n j) ↦ fun i ↦ d i • y i)^[t]) x = 0)
    (x : ∀ j : Fin r, ZMod (n j)) :
    SimpleGraph.orbitHit (fun y i ↦ d i • y i) 0 hreach x =
      Finset.univ.sup (fun j ↦ SimpleGraph.orbitHit (d j • ·) 0 (hreach_j j) (x j)) := by
  apply le_antisymm
  · refine SimpleGraph.orbitHit_min _ 0 hreach (funext fun j ↦ ?_)
    rw [prodMGraph_iterate_apply, Pi.zero_apply]
    exact zmod_iterate_eq_zero_of_orbitHit_le (hreach_j j) (Finset.le_sup
      (f := fun i ↦ SimpleGraph.orbitHit (d i • ·) 0 (hreach_j i) (x i)) (Finset.mem_univ j))
  · refine Finset.sup_le fun j _ ↦ SimpleGraph.orbitHit_min _ 0 (hreach_j j) ?_
    rw [← prodMGraph_iterate_apply, SimpleGraph.orbitHit_iterate_eq _ 0 hreach x, Pi.zero_apply]

private lemma orbitHit_zmod_le_powNilIndex {m k : ℕ}
    (hreach : ∀ y : ZMod m, ∃ t : ℕ, ((k • ·)^[t]) y = 0)
    (hdvd_pow : ∃ w : ℕ, 1 ≤ w ∧ m ∣ k ^ w) (y : ZMod m) :
    SimpleGraph.orbitHit (k • ·) 0 hreach y ≤ powNilIndex m k := by
  refine SimpleGraph.orbitHit_min _ 0 hreach ?_
  rw [ZMod.nsmul_iterate_eq_pow_mul,
    (_root_.ZMod.natCast_eq_zero_iff (k ^ powNilIndex m k) m).mpr (dvd_pow_powNilIndex hdvd_pow),
    zero_mul]

private lemma orbitHit_zmod_one_eq_powNilIndex {m k : ℕ} (hm : 1 < m)
    (hreach : ∀ y : ZMod m, ∃ t : ℕ, ((k • ·)^[t]) y = 0)
    (hdvd_pow : ∃ w : ℕ, 1 ≤ w ∧ m ∣ k ^ w) :
    SimpleGraph.orbitHit (k • ·) 0 hreach 1 = powNilIndex m k := by
  apply le_antisymm (orbitHit_zmod_le_powNilIndex hreach hdvd_pow 1)
  refine powNilIndex_le (SimpleGraph.orbitHit_pos_of_ne (k • ·) 0 hreach
    (fun h ↦ hm.ne' (_root_.ZMod.one_eq_zero_iff.mp h))) ?_
  have hit := SimpleGraph.orbitHit_iterate_eq (k • ·) 0 hreach 1
  rwa [ZMod.nsmul_iterate_eq_pow_mul, mul_one, _root_.ZMod.natCast_eq_zero_iff] at hit

private lemma diam_last_le_diam_prodMGraph [∀ j, NeZero (n j)]
    (htree_last : ∀ j : Fin r, (AddGroup.mGraph (ZMod (n j)) (d j)).IsTree)
    (htree_pg : (prodMGraph n d).IsTree) (ilast : Fin r) :
    (AddGroup.mGraph (ZMod (n ilast)) (d ilast)).diam ≤ (prodMGraph n d).diam := by
  classical
  have : Nonempty (ZMod (n ilast)) := ⟨0⟩
  obtain ⟨u, v, p, hp_path, hp_len⟩ :=
    SimpleGraph.IsTree.exists_isPath_length_eq_diam (htree_last ilast)
  let ι : AddGroup.mGraph (ZMod (n ilast)) (d ilast) →g prodMGraph n d :=
    { toFun := Pi.single (M := fun j ↦ ZMod (n j)) ilast
      map_rel' := by
        intro a b hab; rw [AddGroup.mGraph_adj] at hab; rw [prodMGraph_adj]
        refine ⟨fun h ↦ hab.1 (Pi.single_injective (M := fun j ↦ ZMod (n j)) ilast h), ?_⟩
        rcases hab.2 with rfl | rfl
        · left; intro j; by_cases hj : j = ilast
          · subst hj; simp [nsmul_eq_mul]
          · simp [hj]
        · right; intro j; by_cases hj : j = ilast
          · subst hj; simp [nsmul_eq_mul]
          · simp [hj] }
  have hmap_path : (p.map ι).IsPath :=
    hp_path.map (Pi.single_injective (M := fun j ↦ ZMod (n j)) ilast)
  have hle := SimpleGraph.IsTree.isPath_length_le_diam htree_pg hmap_path
  rwa [_root_.SimpleGraph.Walk.length_map, hp_len] at hle

private lemma odd_val_of_two_mul_pow_eq_zero {m k w : ℕ} [NeZero m] (hw : 1 ≤ w)
    (hreach : ∀ y : ZMod m, ∃ t : ℕ, ((k • ·)^[t]) y = 0)
    (h1 : (2 : ZMod m) * (k : ZMod m) ^ (w - 1) = 0)
    {y : ZMod m} (hy : SimpleGraph.orbitHit (k • ·) 0 hreach y = w) : Odd y.val := by
  by_contra hev; rw [_root_.Nat.not_odd_iff_even] at hev; obtain ⟨c, hc⟩ := hev
  have hy0 : ((k • ·)^[w - 1]) y = 0 := by
    have hy_cast : y = (2 : ZMod m) * (c : ZMod m) := by
      rw [← _root_.ZMod.natCast_zmod_val y, hc, ← two_mul, _root_.Nat.cast_mul,
        _root_.Nat.cast_two]
    rw [ZMod.nsmul_iterate_eq_pow_mul, hy_cast, ← mul_assoc,
      mul_comm ((k ^ (w - 1) : ℕ) : ZMod m), _root_.Nat.cast_pow, h1, zero_mul]
  have hle := SimpleGraph.orbitHit_min _ 0 hreach hy0; omega

private lemma coord_iterate_last_eq_pow_of_odd {m k w : ℕ} [NeZero m]
    (h1 : (2 : ZMod m) * (k : ZMod m) ^ (w - 1) = 0) {y : ZMod m} (hodd : Odd y.val) :
    ((k • ·)^[w - 1]) y = (k : ZMod m) ^ (w - 1) := by
  obtain ⟨c, hc⟩ := hodd
  have hy_cast : y = (2 : ZMod m) * (c : ZMod m) + 1 := by
    rw [← _root_.ZMod.natCast_zmod_val y, hc, _root_.Nat.cast_add, _root_.Nat.cast_mul,
      _root_.Nat.cast_two, _root_.Nat.cast_one]
  rw [ZMod.nsmul_iterate_eq_pow_mul, hy_cast, mul_add, mul_one, ← mul_assoc,
    mul_comm ((k ^ (w - 1) : ℕ) : ZMod m), _root_.Nat.cast_pow, h1, zero_mul, zero_add]

private lemma coord_iterate_last_eq_pow_of_even {m k w : ℕ} [NeZero m] (hw : 2 ≤ w)
    (hreach : ∀ y : ZMod m, ∃ t : ℕ, ((k • ·)^[t]) y = 0)
    (h1 : (2 : ZMod m) * (k : ZMod m) ^ (w - 1) = 0)
    (h2 : (2 : ZMod m) * (k : ZMod m) ^ (w - 2) = (k : ZMod m) ^ (w - 1))
    (hkw1_ne : (k : ZMod m) ^ (w - 1) ≠ 0)
    {y : ZMod m} (hy : SimpleGraph.orbitHit (k • ·) 0 hreach y = w - 1) :
    ((k • ·)^[w - 2]) y = (k : ZMod m) ^ (w - 1) := by
  have hy_even : Even y.val := by
    by_contra hodd; rw [_root_.Nat.not_even_iff_odd] at hodd
    have hnz : ((k • ·)^[w - 1]) y ≠ 0 := by
      rw [coord_iterate_last_eq_pow_of_odd h1 hodd]; exact hkw1_ne
    have hz := SimpleGraph.orbitHit_iterate_eq (k • ·) 0 hreach y; rw [hy] at hz; exact hnz hz
  obtain ⟨c, hc⟩ := hy_even
  have hy_cast : y = (2 : ZMod m) * (c : ZMod m) := by
    rw [← _root_.ZMod.natCast_zmod_val y, hc, ← two_mul, _root_.Nat.cast_mul, _root_.Nat.cast_two]
  rw [ZMod.nsmul_iterate_eq_pow_mul, hy_cast, ← mul_assoc,
    mul_comm ((k ^ (w - 2) : ℕ) : ZMod m), _root_.Nat.cast_pow, h2]
  by_cases hc_odd : Odd c
  · obtain ⟨t, ht⟩ := hc_odd
    have hc_cast : (c : ZMod m) = (2 : ZMod m) * (t : ZMod m) + 1 := by
      rw [ht, _root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_two, _root_.Nat.cast_one]
    rw [hc_cast, mul_add, mul_one, ← mul_assoc, mul_comm ((k : ZMod m) ^ (w - 1)), h1,
      zero_mul, zero_add]
  · exfalso; rw [_root_.Nat.not_odd_iff_even] at hc_odd; obtain ⟨t, ht⟩ := hc_odd
    have h0 : ((k • ·)^[w - 2]) y = 0 := by
      rw [ZMod.nsmul_iterate_eq_pow_mul, hy_cast, ← mul_assoc,
        mul_comm ((k ^ (w - 2) : ℕ) : ZMod m), _root_.Nat.cast_pow, h2, ht, ← two_mul,
        _root_.Nat.cast_mul, _root_.Nat.cast_two, ← mul_assoc,
        mul_comm ((k : ZMod m) ^ (w - 1)), h1, zero_mul]
    have hle := SimpleGraph.orbitHit_min _ 0 hreach h0; omega

private lemma even_and_two_mul_eq_zero_of_diam_ne {m k : ℕ} [NeZero m] (hm : 1 < m)
    (hk2 : 2 ≤ k) (hprime : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) (hdvd : k ∣ m)
    (hne_w : 2 ≤ powNilIndex m k)
    (hne_diam : (AddGroup.mGraph (ZMod m) k).diam ≠ 2 * powNilIndex m k) :
    Even m ∧ (2 : ZMod m) * (k : ZMod m) ^ (powNilIndex m k - 1) = 0 := by
  have hk_ne : k ≠ m := fun heq ↦ by
    have hw1 : powNilIndex m k = 1 := (powNilIndex_eq_iff hm le_rfl).mpr
      ⟨by rw [pow_one, heq],
        fun h ↦ _root_.Nat.not_dvd_of_pos_of_lt zero_lt_one hm (by simpa using h)⟩
    omega
  have hgcd : _root_.Nat.gcd k m = k := _root_.Nat.gcd_eq_left hdvd
  have hc3_not : ¬ (Odd m ∨ (Even m ∧
      (2 : ZMod m) * (k : ZMod m) ^ (powNilIndex m k - 1) ≠ 0)) := by
    have h := (ZMod.diam_mGraph_eq_two_mul_iff hm hk2 hprime (by rwa [hgcd])).not
    rw [hgcd] at h; exact h.mp hne_diam
  rcases _root_.Nat.even_or_odd m with hev | hodd
  · refine ⟨hev, ?_⟩; by_contra hnz; exact hc3_not (Or.inr ⟨hev, hnz⟩)
  · exact (hc3_not (Or.inl hodd)).elim

private lemma orbitHit_pi_eq_last_of_prev_le (ilast : Fin r)
    (hreach_j : ∀ j : Fin r, ∀ y : ZMod (n j), ∃ t : ℕ, ((d j • ·)^[t]) y = 0)
    (hreach : ∀ x : ∀ j : Fin r, ZMod (n j), ∃ t : ℕ,
      ((fun y : ∀ j : Fin r, ZMod (n j) ↦ fun i ↦ d i • y i)^[t]) x = 0)
    {bound : ℕ} {x : ∀ j : Fin r, ZMod (n j)}
    (hx : bound + 1 ≤ SimpleGraph.orbitHit (fun y i ↦ d i • y i) 0 hreach x)
    (hhit_j : ∀ j : Fin r, j ≠ ilast →
      SimpleGraph.orbitHit (d j • ·) 0 (hreach_j j) (x j) ≤ bound) :
    SimpleGraph.orbitHit (fun y i ↦ d i • y i) 0 hreach x =
      SimpleGraph.orbitHit (d ilast • ·) 0 (hreach_j ilast) (x ilast) := by
  rw [orbitHit_pi_eq_sup hreach_j hreach x]; apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_; by_cases hj : j = ilast
    · subst hj; exact le_rfl
    · rw [orbitHit_pi_eq_sup hreach_j hreach x] at hx; by_contra hlt; push Not at hlt
      have hbad : Finset.univ.sup
          (fun i ↦ SimpleGraph.orbitHit (d i • ·) 0 (hreach_j i) (x i)) ≤ bound :=
        Finset.sup_le fun i _ ↦ by
          by_cases hi : i = ilast
          · subst hi; exact (hhit_j j hj).trans' (by omega)
          · exact hhit_j i hi
      omega
  · exact Finset.le_sup (f := fun i ↦ SimpleGraph.orbitHit (d i • ·) 0 (hreach_j i) (x i))
      (Finset.mem_univ ilast)

private lemma prodMGraph_upper_of_even_two_mul [∀ j, NeZero (n j)]
    (hn1 : ∀ j, 1 < n j) (ilast : Fin r) (hw2 : 2 ≤ powNilIndex (n ilast) (d ilast))
    (hreach_j : ∀ j : Fin r, ∀ y : ZMod (n j), ∃ t : ℕ, ((d j • ·)^[t]) y = 0)
    (hreach : ∀ x : ∀ j : Fin r, ZMod (n j), ∃ t : ℕ,
      ((fun y : ∀ j : Fin r, ZMod (n j) ↦ fun i ↦ d i • y i)^[t]) x = 0)
    (hconn_pg : (prodMGraph n d).Connected)
    (hdvd_pow : ∀ j : Fin r, ∃ t : ℕ, 1 ≤ t ∧ n j ∣ d j ^ t)
    (hhit_le_last : ∀ x : ∀ j : Fin r, ZMod (n j),
      SimpleGraph.orbitHit (fun y i ↦ d i • y i) 0 hreach x ≤ powNilIndex (n ilast) (d ilast))
    (hdist0 : ∀ x : ∀ j : Fin r, ZMod (n j), (prodMGraph n d).dist x 0 =
      SimpleGraph.orbitHit (fun y i ↦ d i • y i) 0 hreach x)
    {bound : ℕ} (hblo : powNilIndex (n ilast) (d ilast) - 2 ≤ bound)
    (hbhi : bound ≤ powNilIndex (n ilast) (d ilast) - 1)
    (hw_bound : ∀ j : Fin r, j ≠ ilast → powNilIndex (n j) (d j) ≤ bound)
    (h1 : (2 : ZMod (n ilast)) *
      (d ilast : ZMod (n ilast)) ^ (powNilIndex (n ilast) (d ilast) - 1) = 0)
    (h2_cond : bound = powNilIndex (n ilast) (d ilast) - 2 →
      (2 : ZMod (n ilast)) * (d ilast : ZMod (n ilast)) ^ (powNilIndex (n ilast) (d ilast) - 2) =
        (d ilast : ZMod (n ilast)) ^ (powNilIndex (n ilast) (d ilast) - 1)) :
    (prodMGraph n d).diam ≤ bound + powNilIndex (n ilast) (d ilast) := by
  let w_last := powNilIndex (n ilast) (d ilast)
  let F : (∀ j : Fin r, ZMod (n j)) → (∀ j : Fin r, ZMod (n j)) := fun y i ↦ d i • y i
  let z' : ∀ j : Fin r, ZMod (n j) :=
    Pi.single (M := fun j ↦ ZMod (n j)) ilast ((d ilast : ZMod (n ilast)) ^ (w_last - 1))
  have hndvd_w1 := not_dvd_pow_sub_one_powNilIndex (hn1 ilast) (hdvd_pow ilast)
  have hkw1_ne : (d ilast : ZMod (n ilast)) ^ (w_last - 1) ≠ 0 := fun h0 ↦
    hndvd_w1 (by rwa [← _root_.Nat.cast_pow, _root_.ZMod.natCast_eq_zero_iff] at h0)
  have hstep_dist : ∀ x : ∀ j : Fin r, ZMod (n j),
      bound + 1 ≤ SimpleGraph.orbitHit F 0 hreach x → (prodMGraph n d).dist x z' ≤ w_last - 1 := by
    intro x hx
    have hhit_j : ∀ j : Fin r, j ≠ ilast →
        SimpleGraph.orbitHit (d j • ·) 0 (hreach_j j) (x j) ≤ bound := fun j hj ↦
      (orbitHit_zmod_le_powNilIndex (hreach_j j) (hdvd_pow j) (x j)).trans (hw_bound j hj)
    dsimp only [F] at hx
    have hsup := orbitHit_pi_eq_last_of_prev_le ilast hreach_j hreach hx hhit_j
    have hlast_le := orbitHit_zmod_le_powNilIndex (hreach_j ilast) (hdvd_pow ilast) (x ilast)
    rcases eq_or_lt_of_le hlast_le with hxw | hxw
    · have hodd := odd_val_of_two_mul_pow_eq_zero (by omega : 1 ≤ w_last) (hreach_j ilast) h1 hxw
      have hiter : (F^[w_last - 1]) x = z' := by
        ext j; rw [prodMGraph_iterate_apply]; by_cases hj : j = ilast
        · subst hj; dsimp only [z']; rw [Pi.single_eq_same]
          exact coord_iterate_last_eq_pow_of_odd h1 hodd
        · dsimp only [z']; rw [Pi.single_eq_of_ne hj]
          exact zmod_iterate_eq_zero_of_orbitHit_le (hreach_j j) ((hhit_j j hj).trans (by omega))
      rw [prodMGraph_def]; exact SimpleGraph.orbitGraph_dist_le_of_iterate F hiter
    · have hbeq : bound = w_last - 2 := by omega
      have hxw1 : SimpleGraph.orbitHit (d ilast • ·) 0 (hreach_j ilast) (x ilast) = w_last - 1 := by
        omega
      have hiter : (F^[w_last - 2]) x = z' := by
        ext j; rw [prodMGraph_iterate_apply]; by_cases hj : j = ilast
        · subst hj; dsimp only [z']; rw [Pi.single_eq_same]
          exact coord_iterate_last_eq_pow_of_even hw2 (hreach_j j) h1 (h2_cond hbeq) hkw1_ne hxw1
        · dsimp only [z']; rw [Pi.single_eq_of_ne hj]
          exact zmod_iterate_eq_zero_of_orbitHit_le (hreach_j j) ((hhit_j j hj).trans (by omega))
      rw [prodMGraph_def]
      exact (SimpleGraph.orbitGraph_dist_le_of_iterate F hiter).trans (by omega)
  obtain ⟨u, v, huv⟩ := (prodMGraph n d).exists_dist_eq_diam; rw [← huv]
  by_cases hu : SimpleGraph.orbitHit F 0 hreach u ≤ bound
  · have htri := hconn_pg.dist_triangle (u := u) (v := 0) (w := v); have hv := hhit_le_last v
    dsimp only [F] at hu
    rw [hdist0 u, _root_.SimpleGraph.dist_comm (u := 0) (v := v), hdist0 v] at htri
    omega
  · by_cases hv : SimpleGraph.orbitHit F 0 hreach v ≤ bound
    · have htri := hconn_pg.dist_triangle (u := u) (v := 0) (w := v); have hu' := hhit_le_last u
      dsimp only [F] at hv
      rw [hdist0 u, _root_.SimpleGraph.dist_comm (u := 0) (v := v), hdist0 v] at htri
      omega
    · push Not at hu hv; have hdu := hstep_dist u (by omega); have hdv := hstep_dist v (by omega)
      have htri := hconn_pg.dist_triangle (u := u) (v := z') (w := v)
      rw [_root_.SimpleGraph.dist_comm (u := z') (v := v)] at htri; omega

private lemma prodMGraph_orbitHit_single (hn1 : ∀ j, 1 < n j)
    (hreach_j : ∀ j : Fin r, ∀ y : ZMod (n j), ∃ t : ℕ, ((d j • ·)^[t]) y = 0)
    (hreach : ∀ x : ∀ j : Fin r, ZMod (n j), ∃ t : ℕ,
      ((fun y : ∀ j : Fin r, ZMod (n j) ↦ fun i ↦ d i • y i)^[t]) x = 0)
    (hdvd_pow : ∀ j : Fin r, ∃ t : ℕ, 1 ≤ t ∧ n j ∣ d j ^ t) (j : Fin r) :
    SimpleGraph.orbitHit (fun y i ↦ d i • y i) 0 hreach
      (Pi.single (M := fun i ↦ ZMod (n i)) j 1) = powNilIndex (n j) (d j) := by
  rw [orbitHit_pi_eq_sup hreach_j hreach]; apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_; by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same]
      exact (orbitHit_zmod_one_eq_powNilIndex (hn1 i) (hreach_j i) (hdvd_pow i)).le
    · simp only [Pi.single_eq_of_ne hij, (SimpleGraph.orbitHit_eq_zero_iff _ _ _).mpr rfl]
      exact _root_.Nat.zero_le _
  · rw [← orbitHit_zmod_one_eq_powNilIndex (hn1 j) (hreach_j j) (hdvd_pow j)]
    have hsup := Finset.le_sup (f := fun i ↦ SimpleGraph.orbitHit (d i • ·) 0 (hreach_j i)
      (Pi.single (M := fun i ↦ ZMod (n i)) j 1 i)) (Finset.mem_univ j)
    simpa only [Pi.single_eq_same] using hsup

private lemma prodMGraph_dist_single_prev_last (hn1 : ∀ j, 1 < n j)
    (hreach_j : ∀ j : Fin r, ∀ y : ZMod (n j), ∃ t : ℕ, ((d j • ·)^[t]) y = 0)
    (hreach : ∀ x : ∀ j : Fin r, ZMod (n j), ∃ t : ℕ,
      ((fun y : ∀ j : Fin r, ZMod (n j) ↦ fun i ↦ d i • y i)^[t]) x = 0)
    (hdvd_pow : ∀ j : Fin r, ∃ t : ℕ, 1 ≤ t ∧ n j ∣ d j ^ t)
    {iprev ilast : Fin r} (hne : iprev ≠ ilast) :
    (prodMGraph n d).dist (Pi.single (M := fun i ↦ ZMod (n i)) iprev 1)
      (Pi.single (M := fun i ↦ ZMod (n i)) ilast 1) =
      powNilIndex (n iprev) (d iprev) + powNilIndex (n ilast) (d ilast) := by
  let F : (∀ j : Fin r, ZMod (n j)) → (∀ j : Fin r, ZMod (n j)) := fun y j ↦ d j • y j
  have hF0 : F 0 = 0 := funext fun j ↦ smul_zero (d j)
  let u : ∀ j : Fin r, ZMod (n j) := Pi.single (M := fun i ↦ ZMod (n i)) iprev 1
  let v : ∀ j : Fin r, ZMod (n j) := Pi.single (M := fun i ↦ ZMod (n i)) ilast 1
  have hu_hit := prodMGraph_orbitHit_single hn1 hreach_j hreach hdvd_pow iprev
  have hv_hit := prodMGraph_orbitHit_single hn1 hreach_j hreach hdvd_pow ilast
  have hw_pos : ∀ j, 1 ≤ powNilIndex (n j) (d j) := fun j ↦ powNilIndex_pos (hdvd_pow j)
  have hv0 : v ≠ 0 := fun h ↦ by
    have hhit := congrArg (SimpleGraph.orbitHit F 0 hreach) h
    rw [hv_hit, (SimpleGraph.orbitHit_eq_zero_iff _ _ _).mpr rfl] at hhit
    have := hw_pos ilast; omega
  have hpen : (F^[SimpleGraph.orbitHit F 0 hreach u - 1]) u ≠
      (F^[SimpleGraph.orbitHit F 0 hreach v - 1]) v := by
    intro heq; have hcoord := congrFun heq ilast
    have hleft : ((F^[SimpleGraph.orbitHit F 0 hreach u - 1]) u) ilast = 0 := by
      rw [prodMGraph_iterate_apply, show u ilast = 0 from Pi.single_eq_of_ne hne.symm 1]
      exact zmod_iterate_eq_zero_of_orbitHit_le (hreach_j ilast)
        (by rw [(SimpleGraph.orbitHit_eq_zero_iff _ _ _).mpr rfl]; exact _root_.Nat.zero_le _)
    have hright : ((F^[SimpleGraph.orbitHit F 0 hreach v - 1]) v) ilast ≠ 0 := by
      rw [prodMGraph_iterate_apply, hv_hit]; intro hz
      have hmin := SimpleGraph.orbitHit_min (d ilast • ·) 0 (hreach_j ilast) hz
      have h1_hit : SimpleGraph.orbitHit (d ilast • ·) 0 (hreach_j ilast) (v ilast) =
          powNilIndex (n ilast) (d ilast) := by
        simp only [v, Pi.single_eq_same]
        exact orbitHit_zmod_one_eq_powNilIndex (hn1 ilast) (hreach_j ilast) (hdvd_pow ilast)
      have := hw_pos ilast; omega
    exact hright (hcoord.symm.trans hleft)
  have hdist := SimpleGraph.orbitGraph_dist_eq_add_of_penultimate_ne F 0 hreach hF0 hv0 hpen
  rwa [hu_hit, hv_hit, ← prodMGraph_def] at hdist

end ProdMGraphHelpers

/-- If every prime dividing `n j` divides `d j` for each `j`, then `prodMGraph n d` is a tree. -/
theorem isTree_prodMGraph {r : ℕ} {n d : Fin r → ℕ} [∀ j, NeZero (n j)]
    (hprime : ∀ j : Fin r, ∀ p : ℕ, p.Prime → p ∣ n j → p ∣ d j) :
    (prodMGraph n d).IsTree := by
  have hreach_j : ∀ j : Fin r, ∀ y : ZMod (n j), ∃ t : ℕ, ((d j • ·)^[t]) y = 0 := fun j ↦
    AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod (n j)) (d j)
      (fun p hp hpn ↦ hprime j p hp (_root_.Nat.card_zmod (n j) ▸ hpn))
  have hreach : ∀ x : ∀ j : Fin r, ZMod (n j), ∃ t : ℕ,
      ((fun y : ∀ j : Fin r, ZMod (n j) ↦ fun i ↦ d i • y i)^[t]) x = 0 := fun x ↦
    ⟨Finset.univ.sup (fun j ↦ SimpleGraph.orbitHit (d j • ·) 0 (hreach_j j) (x j)), by
      ext j; rw [prodMGraph_iterate_apply, Pi.zero_apply]
      exact zmod_iterate_eq_zero_of_orbitHit_le (hreach_j j) (Finset.le_sup
        (f := fun i ↦ SimpleGraph.orbitHit (d i • ·) 0 (hreach_j i) (x i)) (Finset.mem_univ j))⟩
  rw [prodMGraph_def]
  exact SimpleGraph.orbitGraph_isTree_of_forall_iterate _ 0 hreach (funext fun _ ↦ smul_zero _)

/-- If every prime dividing `n j` divides `d j` for each `j`, then `prodMGraph n d` is
connected. -/
theorem connected_prodMGraph {r : ℕ} {n d : Fin r → ℕ} [∀ j, NeZero (n j)]
    (hprime : ∀ j : Fin r, ∀ p : ℕ, p.Prime → p ∣ n j → p ∣ d j) :
    (prodMGraph n d).Connected :=
  (isTree_prodMGraph hprime).connected

/-- Diameter classification for `prodMGraph n (fun j ↦ Nat.gcd m (n j))` along a chain of
moduli `n : Fin r → ℕ` (`2 ≤ r`, `1 < n j`, `i ≤ j → n i ∣ n j`) when every prime dividing
`∏ j, n j` divides `m`. Letting `d j := Nat.gcd m (n j)`, `w j := powNilIndex (n j) (d j)`,
`ilast := ⟨r - 1, ...⟩`, `iprev := ⟨r - 2, ...⟩`:
1. If `w iprev = w ilast` or `diam(d ilast-G(ZMod (n ilast))) = 2 * w ilast`, then
   `diam(prodMGraph n d) = 2 * w ilast` (and `= w iprev + w ilast` when `w iprev = w ilast`).
2. If `w iprev = w ilast - 1` and `diam(d ilast-G(ZMod (n ilast))) ≠ 2 * w ilast`, then
   `diam(prodMGraph n d) = 2 * w ilast - 1`.
3. If `w iprev + 2 ≤ w ilast`, then `diam(prodMGraph n d) = diam(d ilast-G(ZMod (n ilast)))`. -/
theorem diam_prodMGraph {r : ℕ} (hr : 2 ≤ r) {n : Fin r → ℕ} [∀ j, NeZero (n j)]
    (hn1 : ∀ j, 1 < n j) (hchain : ∀ i j : Fin r, i ≤ j → n i ∣ n j) {m : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    let d : Fin r → ℕ := fun j ↦ _root_.Nat.gcd m (n j)
    let w : Fin r → ℕ := fun j ↦ powNilIndex (n j) (d j)
    let ilast : Fin r := ⟨r - 1, by omega⟩
    let iprev : Fin r := ⟨r - 2, by omega⟩
    let diam_pg := (prodMGraph n d).diam
    let diam_last := (AddGroup.mGraph (ZMod (n ilast)) (d ilast)).diam
    ((w iprev = w ilast ∨ diam_last = 2 * w ilast) → diam_pg = 2 * w ilast) ∧
      (w iprev = w ilast → diam_pg = w iprev + w ilast) ∧
      ((w iprev = w ilast - 1 ∧ diam_last ≠ 2 * w ilast) → diam_pg = 2 * w ilast - 1) ∧
      (w iprev + 2 ≤ w ilast → diam_pg = diam_last) := by
  classical
  let d : Fin r → ℕ := fun j ↦ _root_.Nat.gcd m (n j)
  let w : Fin r → ℕ := fun j ↦ powNilIndex (n j) (d j)
  let ilast : Fin r := ⟨r - 1, by omega⟩; let iprev : Fin r := ⟨r - 2, by omega⟩
  let F : (∀ j : Fin r, ZMod (n j)) → (∀ j : Fin r, ZMod (n j)) := fun y j ↦ d j • y j
  have hF0 : F 0 = 0 := funext fun j ↦ smul_zero (d j)
  have hprime_j : ∀ j : Fin r, ∀ p : ℕ, p.Prime → p ∣ n j → p ∣ d j := fun j p hp hpn ↦
    _root_.Nat.dvd_gcd (hprime p hp (hpn.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))) hpn
  have hdvd_pow : ∀ j : Fin r, ∃ t : ℕ, 1 ≤ t ∧ n j ∣ d j ^ t := fun j ↦
    exists_pow_dvd_of_forall_prime_dvd (NeZero.pos (n j)) (hprime_j j)
  have hw_pos : ∀ j : Fin r, 1 ≤ w j := fun j ↦ powNilIndex_pos (hdvd_pow j)
  have hd2 : ∀ j : Fin r, 2 ≤ d j := two_le_gcd_of_dvd_prod hn1 hprime
  have hreach_j : ∀ j : Fin r, ∀ y : ZMod (n j), ∃ t : ℕ, ((d j • ·)^[t]) y = 0 := fun j ↦
    AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod (n j)) (d j)
      (fun p hp hpn ↦ hprime_j j p hp (_root_.Nat.card_zmod (n j) ▸ hpn))
  have hreach : ∀ x : ∀ j : Fin r, ZMod (n j), ∃ t : ℕ, (F^[t]) x = 0 := fun x ↦
    ⟨Finset.univ.sup (fun j ↦ SimpleGraph.orbitHit (d j • ·) 0 (hreach_j j) (x j)), by
      ext j; rw [prodMGraph_iterate_apply, Pi.zero_apply]
      exact zmod_iterate_eq_zero_of_orbitHit_le (hreach_j j) (Finset.le_sup
        (f := fun i ↦ SimpleGraph.orbitHit (d i • ·) 0 (hreach_j i) (x i)) (Finset.mem_univ j))⟩
  have hconn_pg : (prodMGraph n d).Connected := connected_prodMGraph hprime_j
  have htree_pg : (prodMGraph n d).IsTree := isTree_prodMGraph hprime_j
  have htree_j : ∀ j : Fin r, (AddGroup.mGraph (ZMod (n j)) (d j)).IsTree := fun j ↦
    AddGroup.isTree_mGraph_of_connected (ZMod.connected_mGraph_of_forall_prime_dvd (hprime_j j))
  have hw_le : ∀ i j : Fin r, i ≤ j → w i ≤ w j := fun i j hij ↦ by
    have hmono := (Nat.gcd_dvd_gcd_and_powNilIndex_le (NeZero.pos (n i)) (NeZero.pos (n j))
      (hchain i j hij) (fun p hp hpj ↦
        hprime p hp (hpj.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))))).2
    simpa only [w, d, _root_.Nat.gcd_comm] using hmono
  have hw_prev : ∀ j : Fin r, j ≠ ilast → w j ≤ w iprev := fun j hj ↦
    hw_le j iprev (Fin.mk_le_mk.mpr (by
      have hjlt : j.1 < r - 1 :=
        lt_of_le_of_ne (_root_.Nat.le_sub_one_of_lt j.2) (fun h ↦ hj (Fin.ext h))
      have hip_val : iprev.1 = r - 2 := rfl; omega))
  have hhit_le_last : ∀ x : ∀ j : Fin r, ZMod (n j),
      SimpleGraph.orbitHit F 0 hreach x ≤ w ilast := fun x ↦ by
    rw [orbitHit_pi_eq_sup hreach_j hreach x]
    exact Finset.sup_le fun j _ ↦
      (orbitHit_zmod_le_powNilIndex (hreach_j j) (hdvd_pow j) (x j)).trans
        (hw_le j ilast (Fin.mk_le_mk.mpr (_root_.Nat.le_sub_one_of_lt j.2)))
  have hdist0 : ∀ x : ∀ j : Fin r, ZMod (n j),
      (prodMGraph n d).dist x 0 = SimpleGraph.orbitHit F 0 hreach x := fun x ↦ by
    rw [prodMGraph_def]; exact SimpleGraph.orbitGraph_dist_eq_orbitHit F 0 hreach hF0 x
  have hdiam_le : (prodMGraph n d).diam ≤ 2 * w ilast := by
    obtain ⟨u, v, huv⟩ := (prodMGraph n d).exists_dist_eq_diam; rw [← huv]
    have htri := hconn_pg.dist_triangle (u := u) (v := 0) (w := v)
    have hu := hhit_le_last u; have hv := hhit_le_last v
    rw [hdist0 u, _root_.SimpleGraph.dist_comm (u := 0) (v := v), hdist0 v] at htri; omega
  have hlast_le_pg := diam_last_le_diam_prodMGraph htree_j htree_pg ilast
  have hiprev_ne : iprev ≠ ilast := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [iprev, ilast] at hv; omega
  have hdist_single : (prodMGraph n d).dist (Pi.single (M := fun i ↦ ZMod (n i)) iprev 1)
      (Pi.single (M := fun i ↦ ZMod (n i)) ilast 1) = w iprev + w ilast :=
    prodMGraph_dist_single_prev_last hn1 hreach_j hreach hdvd_pow hiprev_ne
  have hed_ne := (prodMGraph n d).connected_iff_ediam_ne_top.mp hconn_pg
  have hpart1 : (w iprev = w ilast ∨
      (AddGroup.mGraph (ZMod (n ilast)) (d ilast)).diam = 2 * w ilast) →
      (prodMGraph n d).diam = 2 * w ilast := by
    rintro (heq | hdiam_eq)
    · apply le_antisymm hdiam_le
      have hle := (prodMGraph n d).dist_le_diam hed_ne
        (u := Pi.single (M := fun i ↦ ZMod (n i)) iprev 1)
        (v := Pi.single (M := fun i ↦ ZMod (n i)) ilast 1)
      rw [hdist_single] at hle; omega
    · exact le_antisymm hdiam_le (hdiam_eq ▸ hlast_le_pg)
  have hpart1_sum : w iprev = w ilast → (prodMGraph n d).diam = w iprev + w ilast := fun h ↦ by
    rw [hpart1 (Or.inl h), h]; omega
  have hpart2 : w iprev = w ilast - 1 ∧
      (AddGroup.mGraph (ZMod (n ilast)) (d ilast)).diam ≠ 2 * w ilast →
      (prodMGraph n d).diam = 2 * w ilast - 1 := by
    rintro ⟨hprev, hne_diam⟩; have hw_iprev := hw_pos iprev; have hw2 : 2 ≤ w ilast := by omega
    have hev_h1 := even_and_two_mul_eq_zero_of_diam_ne (hn1 ilast) (hd2 ilast) (hprime_j ilast)
      (_root_.Nat.gcd_dvd_right m (n ilast)) hw2 hne_diam
    have hupper := prodMGraph_upper_of_even_two_mul hn1 ilast hw2 hreach_j hreach hconn_pg hdvd_pow
      hhit_le_last hdist0 (by omega : w ilast - 2 ≤ w ilast - 1) le_rfl
      (fun j hj ↦ (hw_prev j hj).trans (by omega)) hev_h1.2
      (fun h ↦ by dsimp only [w] at hw2 h; omega)
    dsimp only [w] at hw2 hupper
    have hlower : 2 * w ilast - 1 ≤ (prodMGraph n d).diam := by
      have hle := (prodMGraph n d).dist_le_diam hed_ne
        (u := Pi.single (M := fun i ↦ ZMod (n i)) iprev 1)
        (v := Pi.single (M := fun i ↦ ZMod (n i)) ilast 1)
      rw [hdist_single] at hle; omega
    dsimp only [w] at hlower; exact le_antisymm (by omega) hlower
  have hpart3 : w iprev + 2 ≤ w ilast →
      (prodMGraph n d).diam = (AddGroup.mGraph (ZMod (n ilast)) (d ilast)).diam := by
    intro hgap; have hw_iprev := hw_pos iprev; have hw2 : 2 ≤ w ilast := by omega
    have hd_gcd_last : _root_.Nat.gcd (d ilast) (n ilast) = d ilast :=
      _root_.Nat.gcd_eq_left (_root_.Nat.gcd_dvd_right m (n ilast))
    have hdl_ne : _root_.Nat.gcd (d ilast) (n ilast) ≠ n ilast := fun heq ↦ by
      have hw1 : w ilast = 1 := (powNilIndex_eq_iff (hn1 ilast) le_rfl).mpr
        ⟨by rw [pow_one, ← hd_gcd_last, heq],
          fun h ↦ _root_.Nat.not_dvd_of_pos_of_lt zero_lt_one (hn1 ilast) (by simpa using h)⟩
      omega
    have hmem := (ZMod.diam_mGraph_mem_triple (hn1 ilast) (hd2 ilast) (hprime_j ilast) hdl_ne).2
    simp only [hd_gcd_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hw_prev_le : ∀ j : Fin r, j ≠ ilast → w j ≤ w ilast - 2 := fun j hj ↦
      (hw_prev j hj).trans (by omega)
    apply le_antisymm _ hlast_le_pg
    rcases hmem with h2w | h2w1 | h2w2
    · rw [h2w]; exact hdiam_le
    · have hne_diam : (AddGroup.mGraph (ZMod (n ilast)) (d ilast)).diam ≠ 2 * w ilast := by
        rw [h2w1]; omega
      have hev_h1 := even_and_two_mul_eq_zero_of_diam_ne (hn1 ilast) (hd2 ilast) (hprime_j ilast)
        (_root_.Nat.gcd_dvd_right m (n ilast)) hw2 hne_diam
      have hupper := prodMGraph_upper_of_even_two_mul hn1 ilast hw2 hreach_j hreach hconn_pg
        hdvd_pow hhit_le_last hdist0 (by omega : w ilast - 2 ≤ w ilast - 1) le_rfl
        (fun j hj ↦ (hw_prev_le j hj).trans (by omega)) hev_h1.2
        (fun h ↦ by dsimp only [w] at hw2 h; omega)
      dsimp only [w] at hupper h2w1; omega
    · have hc4 := (ZMod.diam_mGraph_eq_two_mul_sub_two_iff (hn1 ilast) (hd2 ilast)
        (hprime_j ilast) hdl_ne).mp (by simpa only [hd_gcd_last] using h2w2)
      rw [hd_gcd_last] at hc4
      have hupper := prodMGraph_upper_of_even_two_mul hn1 ilast hw2 hreach_j hreach hconn_pg
        hdvd_pow hhit_le_last hdist0 le_rfl (by omega) hw_prev_le hc4.2.1 (fun _ ↦ hc4.2.2)
      rw [h2w2]; dsimp only [w] at hw2; omega
  exact ⟨hpart1, hpart1_sum, hpart2, hpart3⟩

/-- Repaired diameter classification for `m-G(H)` and `k-G(H)` (`k = Nat.gcd m (Nat.card H)`)
of an arbitrary finite non-cyclic abelian group `H`, transferred from `diam_prodMGraph` via
`mGraph_iso_gcd_and_prodMGraph`. -/
theorem diam_mGraph_noncyclic {H : Type*} [AddCommGroup H] [Finite H] (hnc : ¬ IsAddCyclic H)
    {m : ℕ} (hm : 1 < m) (hprime : ∀ p : ℕ, p.Prime → p ∣ _root_.Nat.card H → p ∣ m) :
    let l := invariantFactors H
    let d : Fin l.length → ℕ := fun j ↦ _root_.Nat.gcd m l[j]
    let w : Fin l.length → ℕ := fun j ↦ powNilIndex l[j] (d j)
    let k := _root_.Nat.gcd m (_root_.Nat.card H)
    let ilast : Fin l.length := ⟨l.length - 1,
      by have h := two_le_length_invariantFactors_of_not_isAddCyclic hnc; dsimp only [l]; omega⟩
    let iprev : Fin l.length := ⟨l.length - 2,
      by have h := two_le_length_invariantFactors_of_not_isAddCyclic hnc; dsimp only [l]; omega⟩
    let diam_m := (AddGroup.mGraph H m).diam
    let diam_k := (AddGroup.mGraph H k).diam
    let diam_pg := (prodMGraph (fun j : Fin l.length ↦ l[j]) d).diam
    let diam_last := (AddGroup.mGraph (ZMod l[ilast]) (d ilast)).diam
    diam_m = diam_pg ∧ diam_k = diam_pg ∧
      ((w iprev = w ilast ∨ diam_last = 2 * w ilast) → diam_m = 2 * w ilast) ∧
      (w iprev = w ilast → diam_m = w iprev + w ilast) ∧
      ((w iprev = w ilast - 1 ∧ diam_last ≠ 2 * w ilast) → diam_m = 2 * w ilast - 1) ∧
      (w iprev + 2 ≤ w ilast → diam_m = diam_last) := by
  let l := invariantFactors H; let d : Fin l.length → ℕ := fun j ↦ _root_.Nat.gcd m l[j]
  have hl2 := two_le_length_invariantFactors_of_not_isAddCyclic hnc
  have hl := isInvariantFactorChain_invariantFactors H
  have hne : ∀ j : Fin l.length, NeZero l[j] := fun j ↦ ⟨(hl.pos (List.getElem_mem j.2)).ne'⟩
  have hn1 : ∀ j : Fin l.length, 1 < l[j] := fun j ↦ hl.one_lt (List.getElem_mem j.2)
  have hchain : ∀ i j : Fin l.length, i ≤ j → l[i] ∣ l[j] := fun i j hij ↦ hl.dvd_of_le hij
  have hprod_fin : (∏ j : Fin l.length, l[j]) = _root_.Nat.card H := by
    rw [prod_fin_getElem l, prod_invariantFactors H]
  have hprime_fin : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin l.length, l[j]) → p ∣ m := by rwa [hprod_fin]
  obtain ⟨_, _, _, ⟨iso_mpg⟩, ⟨iso_kpg⟩⟩ := mGraph_iso_gcd_and_prodMGraph hnc hm hprime
  have hm_eq := SimpleGraph.Iso.diam_eq iso_mpg.symm
  have hk_eq := SimpleGraph.Iso.diam_eq iso_kpg.symm
  obtain ⟨h1, h1s, h2, h3⟩ := diam_prodMGraph hl2 hn1 hchain hprime_fin
  exact ⟨hm_eq, hk_eq, fun hc ↦ hm_eq.trans (h1 hc), fun hc ↦ hm_eq.trans (h1s hc),
    fun hc ↦ hm_eq.trans (h2 hc), fun hc ↦ hm_eq.trans (h3 hc)⟩

/-- Counterexample for the reversed prime condition: on `ZMod 2 × ZMod 6` (`n = 12`),
`m = 2` satisfies `∀ p, p.Prime → p ∣ 2 → p ∣ 12`, yet `d₂ = gcd(2, 6) = 2`, no positive power
of `2` is divisible by `6`, and `2-G(ZMod 2 × ZMod 6)` is disconnected. -/
theorem ncdim_counterexample_zmod_2_6_2 :
    (∀ p : ℕ, p.Prime → p ∣ 2 → p ∣ 12) ∧ _root_.Nat.gcd 2 6 = 2 ∧
      (¬ ∃ w : ℕ, 1 ≤ w ∧ 6 ∣ 2 ^ w) ∧ ¬ (AddGroup.mGraph (ZMod 2 × ZMod 6) 2).Connected ∧
      _root_.Nat.card (ZMod 2 × ZMod 6) = 12 ∧ ¬ IsAddCyclic (ZMod 2 × ZMod 6) ∧
      invariantFactors (ZMod 2 × ZMod 6) = [2, 6] := by
  have hcard : _root_.Nat.card (ZMod 2 × ZMod 6) = 12 := by
    rw [_root_.Nat.card_prod, _root_.Nat.card_zmod, _root_.Nat.card_zmod]
  have hinv : invariantFactors (ZMod 2 × ZMod 6) = [2, 6] := by
    rw [invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide)]
    decide
  have hnc : ¬ IsAddCyclic (ZMod 2 × ZMod 6) := by
    rw [isAddCyclic_iff_length_invariantFactors_le_one, hinv]
    decide
  refine ⟨fun _ _ h ↦ h.trans (by decide), by decide, ?_, ?_, hcard, hnc, hinv⟩
  · rintro ⟨w, _, hd⟩
    have h32 : 3 ∣ 2 := _root_.Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 6).trans hd)
    revert h32; decide
  · intro hconn
    have hp := (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod 2 × ZMod 6) 2).mp hconn
      3 _root_.Nat.prime_three
      (by rw [_root_.Nat.card_prod, _root_.Nat.card_zmod, _root_.Nat.card_zmod]; decide)
    revert hp; decide

/-- Counterexample for `w_{i-1} + w_i = 2 w_i`: on `ZMod 3 × ZMod 9` with `m = 3`,
`invariantFactors = [3, 9]`, `d₁ = d₂ = 3`, `w₁ = 1`, `w₂ = 2`, and
`diam(3-G(ZMod 9)) = diam(3-G(ZMod 3 × ZMod 9)) = 4 = 2 * w₂`, yet `w₁ + w₂ = 3 ≠ 4`. -/
theorem ncdim_part1_sum_counterexample :
    invariantFactors (ZMod 3 × ZMod 9) = [3, 9] ∧
      powNilIndex 3 (_root_.Nat.gcd 3 3) = 1 ∧ powNilIndex 9 (_root_.Nat.gcd 3 9) = 2 ∧
      (AddGroup.mGraph (ZMod 9) 3).diam = 4 ∧ (AddGroup.mGraph (ZMod 3 × ZMod 9) 3).diam = 4 ∧
      powNilIndex 3 (_root_.Nat.gcd 3 3) + powNilIndex 9 (_root_.Nat.gcd 3 9) ≠
        2 * powNilIndex 9 (_root_.Nat.gcd 3 9) ∧
      ¬ IsAddCyclic (ZMod 3 × ZMod 9) ∧ _root_.Nat.card (ZMod 3 × ZMod 9) = 27 ∧
      (∀ p : ℕ, p.Prime → p ∣ _root_.Nat.card (ZMod 3 × ZMod 9) → p ∣ 3) := by
  have hinv := invariantFactors_zmod_prod_zmod_of_one_lt_gcd (a := 3) (b := 9) (by decide)
  have hw1 : powNilIndex 3 (_root_.Nat.gcd 3 3) = 1 := by
    rw [show _root_.Nat.gcd 3 3 = 3 by decide, powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hw2 : powNilIndex 9 (_root_.Nat.gcd 3 9) = 2 := by
    rw [show _root_.Nat.gcd 3 9 = 3 by decide, powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hprime9 : ∀ p : ℕ, p.Prime → p ∣ 9 → p ∣ 3 := fun p hp hp9 ↦ by
    have hle := _root_.Nat.le_of_dvd (by decide) hp9
    interval_cases p <;> first | (exfalso; revert hp hp9; decide) | decide
  have hdiam9 : (AddGroup.mGraph (ZMod 9) 3).diam = 4 := by
    have hd := (ZMod.diam_mGraph_of_odd (m := 3) (n := 9) (by decide) (by decide)
      hprime9 (by decide)).1
    rwa [hw2] at hd
  have hdiam_prod : (AddGroup.mGraph (ZMod 3 × ZMod 9) 3).diam = 4 := by
    have hne39 : ∀ j : Fin 2, NeZero (![3, 9] j) := fun j ↦ by fin_cases j <;> exact ⟨by decide⟩
    have hn1 : ∀ j : Fin 2, 1 < ![3, 9] j := fun j ↦ by fin_cases j <;> decide
    have hchain : ∀ i j : Fin 2, i ≤ j → ![3, 9] i ∣ ![3, 9] j := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    have hprime39 : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin 2, ![3, 9] j) → p ∣ 3 := fun p hp hp27 ↦ by
      have hp' : p ∣ 27 := by simpa [Fin.prod_univ_two] using hp27
      have hle := _root_.Nat.le_of_dvd (by decide) hp'
      interval_cases p <;> first | (exfalso; revert hp hp'; decide) | decide
    have hw9 : powNilIndex 9 3 = 2 := by simpa using hw2
    have hpg := (diam_prodMGraph (by decide : 2 ≤ 2) hn1 hchain hprime39).1 (Or.inr (by
      change (AddGroup.mGraph (ZMod 9) 3).diam = 2 * powNilIndex 9 3; rw [hw9]; exact hdiam9))
    have hconst : prodMGraph ![3, 9] (fun j : Fin 2 ↦ _root_.Nat.gcd 3 (![3, 9] j)) =
        AddGroup.mGraph (∀ j : Fin 2, ZMod (![3, 9] j)) 3 :=
      prodMGraph_eq_mGraph_of_const (fun j ↦ by fin_cases j <;> decide)
    let e : (ZMod 3 × ZMod 9) ≃+ ∀ j : Fin 2, ZMod (![3, 9] j) :=
      { toFun := fun p j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun j ↦ by fin_cases j <;> rfl }
    rw [hconst, SimpleGraph.Iso.diam_eq (AddGroup.AddEquiv.mGraphIso e 3)] at hpg
    change (AddGroup.mGraph (ZMod 3 × ZMod 9) 3).diam = 2 * powNilIndex 9 3 at hpg; rwa [hw9] at hpg
  have hnc : ¬ IsAddCyclic (ZMod 3 × ZMod 9) := by
    rw [isAddCyclic_iff_length_invariantFactors_le_one, hinv]
    decide
  have hcard : _root_.Nat.card (ZMod 3 × ZMod 9) = 27 := by
    rw [_root_.Nat.card_prod, _root_.Nat.card_zmod, _root_.Nat.card_zmod]
  have hprime27 : ∀ p : ℕ, p.Prime → p ∣ _root_.Nat.card (ZMod 3 × ZMod 9) → p ∣ 3 := by
    rw [hcard]
    exact fun p hp hp27 ↦ hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by exact hp27)
  refine ⟨hinv, hw1, hw2, hdiam9, hdiam_prod, ?_, hnc, hcard, hprime27⟩
  rw [hw1, hw2]; decide

end AddCommGroup

end Papers.arxiv_2601_10830
