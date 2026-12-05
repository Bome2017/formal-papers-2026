module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2603_19669.CyclicTwoPower
public import Papers.arxiv_2603_19669.MixedEvenK2
public import Papers.arxiv_2603_19669.ProdTwoPower

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2603.19669v1`

Formal counterexamples on canonical finite abelian group and `poeAddGraph` carriers disproving
the six statement discrepancies in `POE_GROUP_WISE.tex`:

1. **Erratum 1 (`\label{lcm_lemma}`, lines 114–116)**:
   `erratum_lcm_lemma_counterexample` (`ZMod 4`).
2. **Erratum 2 (`\label{First 2-group}`, lines 1174–1176)**:
   `erratum_first_two_group_counterexample` (`ZMod 8 × ZMod 8`, `12 ≠ 48`; `ZMod 8`, `2 ≠ 4`).
3. **Erratum 3 (`\label{Forth 2-group}`, Sec. 6 Thm. item 3, lines 1214–1228)**:
   `erratum_fourth_two_group_counterexample` (`ZMod 8 × ZMod 8`, `6 ≠ 0`).
4. **Erratum 4 (Sec. 7 `k = 2` & general-`k`, lines 1582–1592, 1697–1704)**:
   - `erratum_mixed_even_general_degree_counterexample`: `(1, 1, 1)` in
     `ZMod 8 × ZMod 3 × ZMod 5` and `ZMod 120` (order `120`, degree `7 ≠ 3 + 5`).
   - `erratum_mixed_even_order_four_comp_counterexample`: `(1, 0, 0)` (order `4`) and `(1, 1, 1)`
     (order `60`) share a component in `ZMod 4 × ZMod 3 × ZMod 5` and `ZMod 60`.
   - `erratum_mixed_even_n1_eq_one_counterexample`: `ZMod 2 × ZMod 9` and `ZMod 18` (`n₁ = 1`).
5. **Erratum 5 (Sec. 8 general-`k`, lines 2222–2224, Intro line 101)**:
   `erratum_odd_composite_general_count_counterexample` on `ZMod 9 × ZMod 5` and `ZMod 45`.
6. **Erratum 6 (`\label{order 2^n}` and Sec. 5 Thm., lines 1036–1061)**:
   `erratum_cyclic_two_pow_n_eq_one_counterexample` on `ZMod 2` and `Multiplicative (ZMod 2)`.
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

section Helpers

private lemma addOrderOf_eq_prime_iff {A : Type*} [AddMonoid A] {p : ℕ} (hp : p.Prime) (x : A) :
    addOrderOf x = p ↔ x ≠ 0 ∧ p • x = 0 :=
  ⟨fun h ↦ ⟨fun hx0 ↦ hp.ne_one (by simpa [hx0] using h.symm),
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])⟩, fun ⟨hx0, hpx⟩ ↦
    (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx)).resolve_left
      fun h1 ↦ hx0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)⟩

private def zmodTripleEquiv {a b c : ℕ} (hab : Nat.Coprime a (b * c)) (hbc : Nat.Coprime b c) :
    ZMod (a * (b * c)) ≃+ ZMod a × ZMod b × ZMod c :=
  ((ZMod.chineseRemainder hab).toAddEquiv).trans
    ((AddEquiv.refl (ZMod a)).prodCongr (ZMod.chineseRemainder hbc).toAddEquiv)

private lemma zmodTripleEquiv_one {a b c : ℕ} (hab : Nat.Coprime a (b * c))
    (hbc : Nat.Coprime b c) : zmodTripleEquiv hab hbc 1 = (1, 1, 1) := by
  dsimp [zmodTripleEquiv]
  rw [show ZMod.chineseRemainder hab 1 = ((1 : ZMod a), (1 : ZMod (b * c))) from map_one _]
  change ((1 : ZMod a), ZMod.chineseRemainder hbc 1) = (1, 1, 1); rw [map_one]; rfl

private def compEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv c := c.ind fun u ↦ by
    change G.connectedComponentMk (e.symm (e u)) = _; rw [e.symm_apply_apply]
  right_inv c := c.ind fun v ↦ by
    change H.connectedComponentMk (e (e.symm v)) = _; rw [e.apply_symm_apply]

private lemma compEquivOfIso_mk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    compEquivOfIso e (G.connectedComponentMk v) = H.connectedComponentMk (e v) := by
  change ConnectedComponent.map e.toHom (G.connectedComponentMk v) = _
  rw [ConnectedComponent.map_mk]; rfl

end Helpers

/-! ### 1. Erratum 1 (`\label{lcm_lemma}`, lines 114–116) -/

/-- **Erratum 1 counterexample** (`POE_GROUP_WISE.tex`, lines 114–116):
in `ZMod 4` (and `Multiplicative (ZMod 4)`), `(1, 1)` gives `2 ≠ 4` and `(1, 3)` gives `1 ≠ 4`. -/
theorem erratum_lcm_lemma_counterexample :
    addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (3 : ZMod 4) = 4 ∧
      addOrderOf ((1 : ZMod 4) + 1) = 2 ∧
      Nat.lcm (addOrderOf (1 : ZMod 4)) (addOrderOf (1 : ZMod 4)) = 4 ∧
      addOrderOf ((1 : ZMod 4) + 1) ≠
        Nat.lcm (addOrderOf (1 : ZMod 4)) (addOrderOf (1 : ZMod 4)) ∧
      addOrderOf ((1 : ZMod 4) + 3) = 1 ∧
      Nat.lcm (addOrderOf (1 : ZMod 4)) (addOrderOf (3 : ZMod 4)) = 4 ∧
      addOrderOf ((1 : ZMod 4) + 3) ≠
        Nat.lcm (addOrderOf (1 : ZMod 4)) (addOrderOf (3 : ZMod 4)) ∧
      orderOf (Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4)) ≠
        Nat.lcm (orderOf (Multiplicative.ofAdd (1 : ZMod 4)))
          (orderOf (Multiplicative.ofAdd (1 : ZMod 4))) := by
  have h1 : addOrderOf (1 : ZMod 4) = 4 := by simp
  have h3 : addOrderOf (3 : ZMod 4) = 4 := by
    rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by rfl, ZMod.addOrderOf_coe 3 (by decide)]; decide
  have h11 : addOrderOf ((1 : ZMod 4) + 1) = 2 := by
    rw [show (1 : ZMod 4) + 1 = ((2 : ℕ) : ZMod 4) by decide,
      ZMod.addOrderOf_coe 2 (by decide)]; decide
  have h13 : addOrderOf ((1 : ZMod 4) + 3) = 1 := by
    rw [show (1 : ZMod 4) + 3 = 0 by decide, addOrderOf_zero]
  refine ⟨h1, h3, h11, by rw [h1]; decide, by rw [h1, h11]; decide, h13, by rw [h1, h3]; decide,
    by rw [h1, h3, h13]; decide, ?_⟩
  rw [← ofAdd_add, orderOf_ofAdd_eq_addOrderOf, orderOf_ofAdd_eq_addOrderOf, h1, h11]; decide

/-! ### 2. Errata 2 and 3 (`\label{First 2-group}`, lines 1174–1228) -/

private def piTwoEightEquiv : (∀ i : Fin 2, ZMod (2 ^ (![3, 3] i))) ≃+ ZMod 8 × ZMod 8 where
  toFun f := (f 0, f 1)
  invFun p | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Erratum 2 counterexample** (`POE_GROUP_WISE.tex`, lines 1174–1176):
on `ZMod 8 × ZMod 8` (`k = 2, n = ![3, 3], t = 2`), the order-`4` element count is `12 ≠ 48`, and on
`ZMod 8` (`k = 1, n = ![3], t = 2`), it is `2 ≠ 4`. -/
theorem erratum_first_two_group_counterexample :
    let n : Fin 2 → ℕ := ![3, 3]
    let n₁ : Fin 1 → ℕ := ![3]
    (Finset.univ.filter fun x : (∀ i : Fin 2, ZMod (2 ^ n i)) ↦ addOrderOf x = 4).card = 12 ∧
      (Finset.univ.filter fun x : ZMod 8 × ZMod 8 ↦ addOrderOf x = 4).card = 12 ∧
      2 ^ (∑ i : Fin 2, min (n i) (2 ^ 2)) - 2 ^ (∑ i : Fin 2, min (n i) (2 ^ (2 - 1))) = 48 ∧
      (Finset.univ.filter fun x : ZMod 8 × ZMod 8 ↦ addOrderOf x = 4).card ≠
        2 ^ (∑ i : Fin 2, min (n i) (2 ^ 2)) - 2 ^ (∑ i : Fin 2, min (n i) (2 ^ (2 - 1))) ∧
      (Finset.univ.filter fun x : ZMod 8 ↦ addOrderOf x = 4).card = 2 ∧
      2 ^ (∑ i : Fin 1, min (n₁ i) (2 ^ 2)) - 2 ^ (∑ i : Fin 1, min (n₁ i) (2 ^ (2 - 1))) = 4 ∧
      (Finset.univ.filter fun x : ZMod 8 ↦ addOrderOf x = 4).card ≠
        2 ^ (∑ i : Fin 1, min (n₁ i) (2 ^ 2)) -
          2 ^ (∑ i : Fin 1, min (n₁ i) (2 ^ (2 - 1))) := by
  let n : Fin 2 → ℕ := ![3, 3]; let n₁ : Fin 1 → ℕ := ![3]
  have hpi :
      (Finset.univ.filter fun x : (∀ i : Fin 2, ZMod (2 ^ n i)) ↦ addOrderOf x = 4).card = 12 := by
    have hc := card_addOrderOf_eq_two_pow_pi_zmod n (t := 2) (by omega)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hc; simpa [n] using hc
  have hprod : (Finset.univ.filter fun x : ZMod 8 × ZMod 8 ↦ addOrderOf x = 4).card = 12 := by
    rw [← hpi]
    exact Finset.card_bij (fun x _ ↦ piTwoEightEquiv.symm x)
      (fun x hx ↦ by simp_all [piTwoEightEquiv.symm.addOrderOf_eq])
      (fun _ _ _ _ h ↦ piTwoEightEquiv.symm.injective h) (fun y hy ↦ ⟨piTwoEightEquiv y,
        by simp_all [piTwoEightEquiv.addOrderOf_eq], piTwoEightEquiv.symm_apply_apply y⟩)
  have hp2 :
      2 ^ (∑ i : Fin 2, min (n i) (2 ^ 2)) - 2 ^ (∑ i : Fin 2, min (n i) (2 ^ (2 - 1))) = 48 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [n]
  have hz8 : (Finset.univ.filter fun x : ZMod 8 ↦ addOrderOf x = 4).card = 2 := by
    rw [card_filter_addOrderOf_zmod_eq_totient (by decide : 4 ∣ 8)]; decide
  have hp1 :
      2 ^ (∑ i : Fin 1, min (n₁ i) (2 ^ 2)) - 2 ^ (∑ i : Fin 1, min (n₁ i) (2 ^ (2 - 1))) = 4 := by
    simp [n₁]
  exact ⟨hpi, hprod, hp2, by rw [hprod, hp2]; decide, hz8, hp1, by rw [hz8, hp1]; decide⟩

/-- **Erratum 3 counterexample** (`POE_GROUP_WISE.tex`, `\label{Forth 2-group}` and Section 6
Theorem item 3, lines 1214–1228): on `ZMod 8 × ZMod 8` (`k = 2, n = ![3, 3], t = 3`), there are
`6` components of order-`8` elements, whereas the paper's formula evaluates to `0`. -/
theorem erratum_fourth_two_group_counterexample :
    let n : Fin 2 → ℕ := ![3, 3]
    let Gpi := poeAddGraph (∀ i : Fin 2, ZMod (2 ^ n i))
    let G := poeAddGraph (ZMod 8 × ZMod 8)
    Nat.card {c : Gpi.ConnectedComponent //
        ∃ u, addOrderOf u = 8 ∧ Gpi.connectedComponentMk u = c} = 6 ∧
      Nat.card {c : G.ConnectedComponent //
        ∃ u, addOrderOf u = 8 ∧ G.connectedComponentMk u = c} = 6 ∧
      (2 ^ (∑ i : Fin 2, min (n i) (2 ^ 3)) -
        2 ^ (∑ i : Fin 2, min (n i) (2 ^ (3 - 1)))) / 2 ^ (2 + 1) = 0 ∧
      Nat.card {c : G.ConnectedComponent //
          ∃ u, addOrderOf u = 8 ∧ G.connectedComponentMk u = c} ≠
        (2 ^ (∑ i : Fin 2, min (n i) (2 ^ 3)) -
          2 ^ (∑ i : Fin 2, min (n i) (2 ^ (3 - 1)))) / 2 ^ (2 + 1) := by
  let n : Fin 2 → ℕ := ![3, 3]; let Gpi := poeAddGraph (∀ i : Fin 2, ZMod (2 ^ n i))
  let G := poeAddGraph (ZMod 8 × ZMod 8)
  have hc := (poeAddGraph_pi_zmod_two_pow_card_components_order_two_pow (by omega : 2 ≤ 2) n
    (fun i ↦ by fin_cases i <;> decide) (t := 3) (by omega)).2
  have hpi : Nat.card {c : Gpi.ConnectedComponent //
      ∃ u, addOrderOf u = 8 ∧ Gpi.connectedComponentMk u = c} = 6 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, hc, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [n]
  let e := poeAddGraphIsoOfAddEquiv piTwoEightEquiv; let eComp := compEquivOfIso e
  have hbij :
      {c : Gpi.ConnectedComponent // ∃ u, addOrderOf u = 8 ∧ Gpi.connectedComponentMk u = c} ≃
        {c : G.ConnectedComponent // ∃ u, addOrderOf u = 8 ∧ G.connectedComponentMk u = c} :=
    Equiv.subtypeEquiv eComp fun c ↦ by
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨piTwoEightEquiv u, by rwa [piTwoEightEquiv.addOrderOf_eq],
          by rw [← poeAddGraphIsoOfAddEquiv_apply piTwoEightEquiv u, ← compEquivOfIso_mk]⟩
      · rintro ⟨v, hv, hvc⟩
        refine ⟨piTwoEightEquiv.symm v, by rwa [piTwoEightEquiv.symm.addOrderOf_eq],
          eComp.injective ?_⟩
        rw [compEquivOfIso_mk, poeAddGraphIsoOfAddEquiv_apply, piTwoEightEquiv.apply_symm_apply,
          hvc]
  have hprod : Nat.card {c : G.ConnectedComponent //
      ∃ u, addOrderOf u = 8 ∧ G.connectedComponentMk u = c} = 6 := by
    rw [← Nat.card_congr hbij, hpi]
  have hpaper :
      (2 ^ (∑ i : Fin 2, min (n i) (2 ^ 3)) -
        2 ^ (∑ i : Fin 2, min (n i) (2 ^ (3 - 1)))) / 2 ^ (2 + 1) = 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [n]
  exact ⟨hpi, hprod, hpaper, by rw [hprod, hpaper]; decide⟩

/-! ### 3. Erratum 4 (Section 7 `k = 2` and General-`k` Theorems, lines 1582–1704) -/

section Erratum4

private lemma prime_addOrderOf_8_3_5_iff (x : ZMod 8 × ZMod 3 × ZMod 5) :
    Nat.Prime (addOrderOf x) ↔
      x = (4, 0, 0) ∨ (x.1 = 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0) ∨
        (x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2 ≠ 0) := by
  constructor
  · intro hp
    have h120 : (120 : ℕ) • x = 0 := by
      ext <;> simp [nsmul_eq_mul, show (120 : ZMod 8) = 0 by decide,
        show (120 : ZMod 3) = 0 by decide, show (120 : ZMod 5) = 0 by decide]
    rcases hp.dvd_mul.mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h120 :
        addOrderOf x ∣ 2 ^ 3 * 3 * 5) with h23 | h5
    · rcases hp.dvd_mul.mp h23 with h2 | h3
      · obtain ⟨hne, hpx⟩ := (addOrderOf_eq_prime_iff Nat.prime_two x).mp
          ((Nat.prime_two.eq_one_or_self_of_dvd _ (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
        have h2' := (by decide : ∀ b : ZMod 3, (2 : ℕ) • b = 0 → b = 0) _ (congrArg (·.2.1) hpx)
        have h3' := (by decide : ∀ c : ZMod 5, (2 : ℕ) • c = 0 → c = 0) _ (congrArg (·.2.2) hpx)
        rcases (by decide : ∀ a : ZMod 8, (2 : ℕ) • a = 0 → a = 0 ∨ a = 4) _
            (congrArg Prod.fst hpx) with h1 | h1 <;>
          [exact absurd (Prod.ext h1 (Prod.ext h2' h3')) hne;
            exact Or.inl (Prod.ext h1 (Prod.ext h2' h3'))]
      · obtain ⟨hne, hpx⟩ := (addOrderOf_eq_prime_iff Nat.prime_three x).mp
          ((Nat.prime_three.eq_one_or_self_of_dvd _ h3).resolve_left hp.ne_one)
        have h1 := (by decide : ∀ a : ZMod 8, (3 : ℕ) • a = 0 → a = 0) _ (congrArg Prod.fst hpx)
        have h3' := (by decide : ∀ c : ZMod 5, (3 : ℕ) • c = 0 → c = 0) _ (congrArg (·.2.2) hpx)
        exact Or.inr (Or.inl ⟨h1, fun hb ↦ hne (Prod.ext h1 (Prod.ext hb h3')), h3'⟩)
    · obtain ⟨hne, hpx⟩ := (addOrderOf_eq_prime_iff Nat.prime_five x).mp
        ((Nat.prime_five.eq_one_or_self_of_dvd _ h5).resolve_left hp.ne_one)
      have h1 := (by decide : ∀ a : ZMod 8, (5 : ℕ) • a = 0 → a = 0) _ (congrArg Prod.fst hpx)
      have h2' := (by decide : ∀ b : ZMod 3, (5 : ℕ) • b = 0 → b = 0) _ (congrArg (·.2.1) hpx)
      exact Or.inr (Or.inr ⟨h1, h2', fun hc ↦ hne (Prod.ext h1 (Prod.ext h2' hc))⟩)
  · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [(addOrderOf_eq_prime_iff Nat.prime_two _).mpr ⟨by decide, by decide⟩]; decide
    · rw [(addOrderOf_eq_prime_iff Nat.prime_three x).mpr ⟨fun h0 ↦ h2 (by rw [h0]; rfl),
        by ext <;> simp [h1, h3, nsmul_eq_mul, show (3 : ZMod 3) = 0 by decide]⟩]; decide
    · rw [(addOrderOf_eq_prime_iff Nat.prime_five x).mpr ⟨fun h0 ↦ h3 (by rw [h0]; rfl),
        by ext <;> simp [h1, h2, nsmul_eq_mul, show (5 : ZMod 5) = 0 by decide]⟩]; decide

private lemma four_nsmul_fst_eq_zero_invariant_8_3_5 {x y : ZMod 8 × ZMod 3 × ZMod 5}
    (hr : (poeAddGraph (ZMod 8 × ZMod 3 × ZMod 5)).Reachable x y) :
    4 • x.1 = 0 ↔ 4 • y.1 = 0 := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rw [poeAddGraph_adj] at hadj
    have h4 : 4 • a.1 + 4 • b.1 = 0 := by
      rw [← smul_add, ← Prod.fst_add]
      rcases (prime_addOrderOf_8_3_5_iff (a + b)).mp hadj.2 with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
        [rw [h]; rw [h]; rw [h]] <;> decide
    exact (⟨fun ha ↦ by simpa [ha] using h4, fun hb ↦ by simpa [hb] using h4⟩ :
      4 • a.1 = 0 ↔ 4 • b.1 = 0).trans ih

/-- **Erratum 4a counterexample** (`POE_GROUP_WISE.tex`, Section 7 general-`k` theorem, line 1702
vs. Introduction line 92): for `k = 3`, `p₂ = 3`, `p₃ = 5` in
`poeAddGraph (ZMod 8 × ZMod 3 × ZMod 5)` (and `poeAddGraph (ZMod 120)`), `(1, 1, 1)` (order `120`)
has exact degree `7 ≠ 3 + 5`. -/
theorem erratum_mixed_even_general_degree_counterexample :
    let G := poeAddGraph (ZMod 8 × ZMod 3 × ZMod 5)
    let H := poeAddGraph (ZMod 120)
    let u : ZMod 8 × ZMod 3 × ZMod 5 := (1, 1, 1)
    addOrderOf u = 120 ∧ G.connectedComponentMk u ≠ G.connectedComponentMk 0 ∧
      (∀ z : ZMod 8 × ZMod 3 × ZMod 5, addOrderOf z = 4 →
        G.connectedComponentMk u ≠ G.connectedComponentMk z) ∧
      G.degree u = 7 ∧ G.degree u ≠ 3 + 5 ∧ ∃ v : ZMod 120, addOrderOf v = 120 ∧
        H.connectedComponentMk v ≠ H.connectedComponentMk 0 ∧
        (∀ z : ZMod 120, addOrderOf z = 4 →
          H.connectedComponentMk v ≠ H.connectedComponentMk z) ∧
        H.degree v = 7 ∧ H.degree v ≠ 3 + 5 := by
  classical
  let G := poeAddGraph (ZMod 8 × ZMod 3 × ZMod 5); let H := poeAddGraph (ZMod 120)
  let u : ZMod 8 × ZMod 3 × ZMod 5 := (1, 1, 1)
  let eAdd := zmodTripleEquiv (a := 8) (b := 3) (c := 5) (by decide) (by decide)
  let e := poeAddGraphIsoOfAddEquiv eAdd; let v := eAdd.symm u
  have hu_ord : addOrderOf u = 120 := by
    dsimp [u]
    rw [← zmodTripleEquiv_one (by decide : Nat.Coprime 8 (3 * 5)) (by decide : Nat.Coprime 3 5),
      eAdd.addOrderOf_eq]; simp
  have h4u : 4 • u.1 ≠ 0 := by decide
  have hne0 : G.connectedComponentMk u ≠ G.connectedComponentMk 0 := fun h ↦
    h4u ((four_nsmul_fst_eq_zero_invariant_8_3_5 (ConnectedComponent.exact h)).mpr (by decide))
  have hnez : ∀ z : ZMod 8 × ZMod 3 × ZMod 5, addOrderOf z = 4 →
      G.connectedComponentMk u ≠ G.connectedComponentMk z := fun z hz h ↦
    h4u ((four_nsmul_fst_eq_zero_invariant_8_3_5 (ConnectedComponent.exact h)).mpr
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        (congrArg Prod.fst (hz ▸ addOrderOf_nsmul_eq_zero z)))))
  have hnbr : G.neighborFinset u = Finset.univ.filter fun w : ZMod 8 × ZMod 3 × ZMod 5 ↦
      (1, 1, 1) ≠ w ∧ ((1, 1, 1) + w = (4, 0, 0) ∨
        (((1, 1, 1) + w).1 = 0 ∧ ((1, 1, 1) + w).2.1 ≠ 0 ∧ ((1, 1, 1) + w).2.2 = 0) ∨
        (((1, 1, 1) + w).1 = 0 ∧ ((1, 1, 1) + w).2.1 = 0 ∧ ((1, 1, 1) + w).2.2 ≠ 0)) := by
    ext w; rw [SimpleGraph.mem_neighborFinset, poeAddGraph_adj, prime_addOrderOf_8_3_5_iff]
    simp [u]
  have hdeg : G.degree u = 7 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; decide
  have hv_ne0 : H.connectedComponentMk v ≠ H.connectedComponentMk 0 := fun h ↦ by
    have hm := congrArg (compEquivOfIso e) h
    rw [compEquivOfIso_mk, compEquivOfIso_mk, poeAddGraphIsoOfAddEquiv_apply,
      poeAddGraphIsoOfAddEquiv_apply, eAdd.apply_symm_apply, map_zero] at hm
    exact hne0 hm
  have hv_nez : ∀ z : ZMod 120, addOrderOf z = 4 →
      H.connectedComponentMk v ≠ H.connectedComponentMk z := fun z hz h ↦ by
    have hm := congrArg (compEquivOfIso e) h
    rw [compEquivOfIso_mk, compEquivOfIso_mk, poeAddGraphIsoOfAddEquiv_apply,
      poeAddGraphIsoOfAddEquiv_apply, eAdd.apply_symm_apply] at hm
    exact hnez (eAdd z) (by rw [eAdd.addOrderOf_eq, hz]) hm
  have hv_deg : H.degree v = 7 := by
    rw [iso_degree_eq e v, poeAddGraphIsoOfAddEquiv_apply, eAdd.apply_symm_apply, hdeg]
  exact ⟨hu_ord, hne0, hnez, hdeg, by rw [hdeg]; decide, v, by rw [eAdd.symm.addOrderOf_eq, hu_ord],
    hv_ne0, hv_nez, hv_deg, by rw [hv_deg]; decide⟩

/-- **Erratum 4b counterexample** (`POE_GROUP_WISE.tex`, Section 7 general-`k` theorem, line 1701
vs. Introduction line 90): in `poeAddGraph (ZMod 4 × ZMod 3 × ZMod 5)` and `poeAddGraph (ZMod 60)`,
`(1, 0, 0)` (order `4`) and `(1, 1, 1)` (order `60`) share a component, yet `60 ∉ {4, 12, 20}`. -/
theorem erratum_mixed_even_order_four_comp_counterexample :
    let G := poeAddGraph (ZMod 4 × ZMod 3 × ZMod 5)
    let H := poeAddGraph (ZMod 60)
    let x₄ : ZMod 4 × ZMod 3 × ZMod 5 := (1, 0, 0)
    let x₆₀ : ZMod 4 × ZMod 3 × ZMod 5 := (1, 1, 1)
    addOrderOf x₄ = 4 ∧ addOrderOf x₆₀ = 60 ∧ G.Adj x₄ (3, 2, 0) ∧ G.Adj (3, 2, 0) x₆₀ ∧
      G.connectedComponentMk x₄ = G.connectedComponentMk x₆₀ ∧
      60 ∉ ({4, 4 * 3, 4 * 5} : Finset ℕ) ∧ ∃ u v : ZMod 60, addOrderOf u = 4 ∧
        addOrderOf v = 60 ∧ H.connectedComponentMk u = H.connectedComponentMk v := by
  let G := poeAddGraph (ZMod 4 × ZMod 3 × ZMod 5)
  let x₄ : ZMod 4 × ZMod 3 × ZMod 5 := (1, 0, 0); let x₆₀ : ZMod 4 × ZMod 3 × ZMod 5 := (1, 1, 1)
  let eAdd := zmodTripleEquiv (a := 4) (b := 3) (c := 5) (by decide) (by decide)
  let e := poeAddGraphIsoOfAddEquiv eAdd; let u := eAdd.symm x₄; let v := eAdd.symm x₆₀
  have hx4 : addOrderOf x₄ = 4 := by
    rw [show x₄ = AddMonoidHom.inl (ZMod 4) (ZMod 3 × ZMod 5) 1 from rfl,
      addOrderOf_injective (AddMonoidHom.inl (ZMod 4) (ZMod 3 × ZMod 5))
        (fun _ _ h ↦ congrArg Prod.fst h)]; simp
  have hx60 : addOrderOf x₆₀ = 60 := by
    dsimp [x₆₀]
    rw [← zmodTripleEquiv_one (by decide : Nat.Coprime 4 (3 * 5)) (by decide : Nat.Coprime 3 5),
      eAdd.addOrderOf_eq]; simp
  have hadj1 : G.Adj x₄ (3, 2, 0) := (poeAddGraph_adj _ _).mpr
    ⟨by decide, by
      rw [(addOrderOf_eq_prime_iff Nat.prime_three _).mpr ⟨by decide, by decide⟩]; decide⟩
  have hadj2 : G.Adj (3, 2, 0) x₆₀ := (poeAddGraph_adj _ _).mpr
    ⟨by decide, by
      rw [(addOrderOf_eq_prime_iff Nat.prime_five _).mpr ⟨by decide, by decide⟩]; decide⟩
  have hcomp : G.connectedComponentMk x₄ = G.connectedComponentMk x₆₀ :=
    ConnectedComponent.sound ((Adj.reachable hadj1).trans (Adj.reachable hadj2))
  have huv : (poeAddGraph (ZMod 60)).connectedComponentMk u =
      (poeAddGraph (ZMod 60)).connectedComponentMk v := by
    apply (compEquivOfIso e).injective
    rw [compEquivOfIso_mk, compEquivOfIso_mk, poeAddGraphIsoOfAddEquiv_apply,
      poeAddGraphIsoOfAddEquiv_apply, show eAdd u = x₄ from eAdd.apply_symm_apply x₄,
      show eAdd v = x₆₀ from eAdd.apply_symm_apply x₆₀]; exact hcomp
  exact ⟨hx4, hx60, hadj1, hadj2, hcomp, by decide, u, v,
    by rw [eAdd.symm.addOrderOf_eq, hx4], by rw [eAdd.symm.addOrderOf_eq, hx60], huv⟩

/-- **Erratum 4c counterexample** (`POE_GROUP_WISE.tex`, Section 7 `k = 2` and general-`k`
theorems, lines 1582–1592, 1697–1704): both omit `2 ≤ n₁`, whereas at `n₁ = 1, p₂ = 3, n₂ = 2`
(`ZMod 2 × ZMod 9` and `ZMod 18`), there are no order-`4` elements and `1` higher component. -/
theorem erratum_mixed_even_n1_eq_one_counterexample :
    let G := poeAddGraph (ZMod 2 × ZMod 9)
    let H := poeAddGraph (ZMod 18)
    ¬ G.Connected ∧ ¬ H.Connected ∧
      (∀ x : ZMod 2 × ZMod 9, addOrderOf x ≠ 4 ∧ addOrderOf x ≠ 12) ∧
      (∀ x : ZMod 18, addOrderOf x ≠ 4 ∧ addOrderOf x ≠ 12) ∧
      Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} = 1 ∧
      Nat.card G.ConnectedComponent = 2 ∧
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} = 1 ∧
      Nat.card H.ConnectedComponent = 2 ∧
      (2 : ℚ) ^ ((1 : ℤ) - 2) * (3 : ℚ) ^ (2 - 1) - 1 = 1 / 2 ∧
      (2 : ℚ) ^ ((1 : ℤ) - 2) * (3 : ℚ) ^ (2 - 1) - 1 ≠ 1 ∧
      (2 ^ (1 - 2) * 3 ^ (2 - 1) - 1 : ℕ) ≠ 1 ∧
      ((1 / 2 : ℕ) * 3 ^ (2 - 1) - 1 : ℕ) ≠ 1 := by
  have hstG := poeAddGraph_two_mul_prime_pow_structure (p₂ := 3) (n₂ := 2)
    (by decide) (by decide) (by omega)
  have hstH := poeAddGraph_two_mul_prime_pow_structure_zmod (p₂ := 3) (n₂ := 2)
    (by decide) (by decide) (by omega)
  have h4 : ¬ 4 ∣ 18 := by decide
  have h12 : ¬ 12 ∣ 18 := by decide
  have hnoG : ∀ x : ZMod 2 × ZMod 9, addOrderOf x ≠ 4 ∧ addOrderOf x ≠ 12 := fun x ↦
    have hd : addOrderOf x ∣ 18 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] using addOrderOf_dvd_natCard x
    ⟨fun h ↦ h4 (h ▸ hd), fun h ↦ h12 (h ▸ hd)⟩
  have hnoH : ∀ x : ZMod 18, addOrderOf x ≠ 4 ∧ addOrderOf x ≠ 12 := fun x ↦
    have hd : addOrderOf x ∣ 18 := by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x
    ⟨fun h ↦ h4 (h ▸ hd), fun h ↦ h12 (h ▸ hd)⟩
  refine ⟨hstG.1, hstH.1, hnoG, hnoH, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
    [simpa using hstG.2.2.1; simpa using hstG.2.2.2.2;
      simpa using hstH.2.2.1; simpa using hstH.2.2.2.2]

end Erratum4

/-! ### 4. Erratum 5 (Section 8 General-`k` Theorem, lines 2222–2224) -/

section Erratum5

private lemma prime_addOrderOf_9_5_iff (x : ZMod 9 × ZMod 5) :
    Nat.Prime (addOrderOf x) ↔ ((x.1 = 3 ∨ x.1 = 6) ∧ x.2 = 0) ∨ (x.1 = 0 ∧ x.2 ≠ 0) := by
  constructor
  · intro hp
    have h45 : (45 : ℕ) • x = 0 := by
      ext <;> simp [nsmul_eq_mul, show (45 : ZMod 9) = 0 by decide,
        show (45 : ZMod 5) = 0 by decide]
    rcases hp.dvd_mul.mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h45 :
        addOrderOf x ∣ 3 ^ 2 * 5) with h3 | h5
    · obtain ⟨hne, hpx⟩ := (addOrderOf_eq_prime_iff Nat.prime_three x).mp
        ((Nat.prime_three.eq_one_or_self_of_dvd _ (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
      exact Or.inl ((by decide : ∀ y : ZMod 9 × ZMod 5,
        y ≠ 0 → (3 : ℕ) • y = 0 → (y.1 = 3 ∨ y.1 = 6) ∧ y.2 = 0) x hne hpx)
    · obtain ⟨hne, hpx⟩ := (addOrderOf_eq_prime_iff Nat.prime_five x).mp
        ((Nat.prime_five.eq_one_or_self_of_dvd _ h5).resolve_left hp.ne_one)
      exact Or.inr ((by decide : ∀ y : ZMod 9 × ZMod 5,
        y ≠ 0 → (5 : ℕ) • y = 0 → y.1 = 0 ∧ y.2 ≠ 0) x hne hpx)
  · rcases x with ⟨a, b⟩
    rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl, h2⟩)
    · rw [(addOrderOf_eq_prime_iff Nat.prime_three _).mpr ⟨by decide, by decide⟩]; decide
    · rw [(addOrderOf_eq_prime_iff Nat.prime_three _).mpr ⟨by decide, by decide⟩]; decide
    · rw [(addOrderOf_eq_prime_iff Nat.prime_five _).mpr ⟨fun h0 ↦ h2 (congrArg Prod.snd h0),
        by ext <;> simp [nsmul_eq_mul, show (5 : ZMod 5) = 0 by decide]⟩]; decide

private lemma poeAddGraph_zmod9_prod_zmod5_adj_iff (x y : ZMod 9 × ZMod 5) :
    (poeAddGraph (ZMod 9 × ZMod 5)).Adj x y ↔
      x ≠ y ∧ (((x.1 + y.1 = 3 ∨ x.1 + y.1 = 6) ∧ x.2 + y.2 = 0) ∨
        (x.1 + y.1 = 0 ∧ x.2 + y.2 ≠ 0)) := by
  rw [poeAddGraph_adj, prime_addOrderOf_9_5_iff (x + y)]; rfl

private lemma zmod9_prod_zmod5_closed {u v : ZMod 9 × ZMod 5}
    (hadj : (poeAddGraph (ZMod 9 × ZMod 5)).Adj u v) :
    (3 : ℕ) • u.1 = 0 ↔ (3 : ℕ) • v.1 = 0 := by
  rw [poeAddGraph_zmod9_prod_zmod5_adj_iff] at hadj
  have hsum : (3 : ℕ) • (u.1 + v.1) = 0 := by
    rcases hadj.2 with ⟨h3 | h6, _⟩ | ⟨h0, _⟩ <;> [rw [h3]; rw [h6]; rw [h0]] <;> decide
  rw [smul_add] at hsum
  exact ⟨fun hu ↦ by simpa [hu] using hsum, fun hv ↦ by simpa [hv] using hsum⟩

private lemma zmod9_prod_zmod5_components :
    let G := poeAddGraph (ZMod 9 × ZMod 5)
    let S₀ : Set (ZMod 9 × ZMod 5) := {x | (3 : ℕ) • x.1 = 0}
    (G.connectedComponentMk (0, 0)).supp = S₀ ∧ (G.connectedComponentMk (1, 0)).supp = S₀ᶜ ∧
      ∀ y ∈ (G.connectedComponentMk (1, 0)).supp, G.degree y = 6 := by
  classical
  let G := poeAddGraph (ZMod 9 × ZMod 5)
  let S₀ : Set (ZMod 9 × ZMod 5) := {x | (3 : ℕ) • x.1 = 0}
  have adj_ind : ∀ {S : Set (ZMod 9 × ZMod 5)} (a₁ a₂ : ZMod 9) (b₁ b₂ : ZMod 5)
      (h1 : (a₁, b₁) ∈ S) (h2 : (a₂, b₂) ∈ S), (a₁, b₁) ≠ (a₂, b₂) →
      ((a₁ + a₂ = 3 ∨ a₁ + a₂ = 6) ∧ b₁ + b₂ = 0) ∨ (a₁ + a₂ = 0 ∧ b₁ + b₂ ≠ 0) →
      (G.induce S).Reachable ⟨(a₁, b₁), h1⟩ ⟨(a₂, b₂), h2⟩ := fun _ _ _ _ _ _ hne hc ↦
    Adj.reachable ((poeAddGraph_zmod9_prod_zmod5_adj_iff _ _).mpr ⟨hne, hc⟩)
  have hconn0 : (G.induce S₀).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨(0, 0), by simp [S₀]⟩⟩ }
    suffices hb : ∀ (z : ZMod 9 × ZMod 5) (hz : z ∈ S₀),
        (G.induce S₀).Reachable ⟨(0, 0), by simp [S₀]⟩ ⟨z, hz⟩ from
      fun u v ↦ (hb u.1 u.2).symm.trans (hb v.1 v.2)
    rintro ⟨a, b⟩ ha
    have h0a : ∀ (x : ZMod 9) (hx : (x, (0 : ZMod 5)) ∈ S₀),
        (G.induce S₀).Reachable ⟨(0, 0), by simp [S₀]⟩ ⟨(x, 0), hx⟩ := fun x hx ↦ by
      rcases (by decide : ∀ z : ZMod 9, (3 : ℕ) • z = 0 → z = 0 ∨ z = 3 ∨ z = 6) x hx with
        rfl | rfl | rfl
      · exact Reachable.refl _
      · exact adj_ind 0 3 0 0 (by simp [S₀]) hx (by decide) (Or.inl ⟨Or.inl (by decide), by decide⟩)
      · exact adj_ind 0 6 0 0 (by simp [S₀]) hx (by decide) (Or.inl ⟨Or.inr (by decide), by decide⟩)
    by_cases hb0 : b = 0
    · subst hb0; exact h0a a ha
    · have hna : (-a, (0 : ZMod 5)) ∈ S₀ := by
        change (3 : ℕ) • (-a) = 0; rw [smul_neg, (ha : (3 : ℕ) • a = 0), neg_zero]
      exact (h0a (-a) hna).trans (adj_ind (-a) a 0 b hna ha
        (fun h ↦ hb0 (congrArg Prod.snd h).symm) (Or.inr ⟨neg_add_cancel a, by simpa using hb0⟩))
  have hsupp0 : (G.connectedComponentMk (0, 0)).supp = S₀ :=
    connectedComponent_supp_eq_of_closed hconn0
      (fun u v hu hadj' ↦ (zmod9_prod_zmod5_closed hadj').mp hu) (by simp [S₀])
  have hmem1 : (1, 0) ∈ S₀ᶜ := by change (3 : ℕ) • (1 : ZMod 9) ≠ 0; decide
  have hconn1 : (G.induce S₀ᶜ).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨(1, 0), hmem1⟩⟩ }
    have s9 : ∀ {a₁ a₂ : ZMod 9}, a₁ ≠ a₂ → a₁ + a₂ = 3 ∨ a₁ + a₂ = 6 →
        ∀ (h1 : (a₁, (0 : ZMod 5)) ∈ S₀ᶜ) (h2 : (a₂, (0 : ZMod 5)) ∈ S₀ᶜ),
        (G.induce S₀ᶜ).Reachable ⟨(a₁, 0), h1⟩ ⟨(a₂, 0), h2⟩ := fun hne hs h1 h2 ↦
      adj_ind _ _ 0 0 h1 h2 (fun h ↦ hne (congrArg Prod.fst h)) (Or.inl ⟨hs, by decide⟩)
    have hcycle : ∀ (a : ZMod 9) (ha : (a, (0 : ZMod 5)) ∈ S₀ᶜ),
        (G.induce S₀ᶜ).Reachable ⟨(1, 0), hmem1⟩ ⟨(a, 0), ha⟩ := fun a ha ↦ by
      have r12 := s9 (by decide) (Or.inl (by decide)) hmem1 (by decide : (2, 0) ∈ S₀ᶜ)
      have r24 := s9 (by decide) (Or.inr (by decide))
        (by decide : (2, 0) ∈ S₀ᶜ) (by decide : (4, 0) ∈ S₀ᶜ)
      have r15 := s9 (by decide) (Or.inr (by decide)) hmem1 (by decide : (5, 0) ∈ S₀ᶜ)
      rcases (by decide : ∀ z : ZMod 9, (3 : ℕ) • z ≠ 0 →
          z = 1 ∨ z = 2 ∨ z = 4 ∨ z = 5 ∨ z = 7 ∨ z = 8) a ha with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact Reachable.refl _
      · exact r12
      · exact r12.trans r24
      · exact r15
      · exact r15.trans (s9 (by decide) (Or.inl (by decide)) _ ha)
      · exact (r12.trans r24).trans (s9 (by decide) (Or.inl (by decide)) _ ha)
    suffices hb : ∀ (z : ZMod 9 × ZMod 5) (hz : z ∈ S₀ᶜ),
        (G.induce S₀ᶜ).Reachable ⟨(1, 0), hmem1⟩ ⟨z, hz⟩ from
      fun u v ↦ (hb u.1 u.2).symm.trans (hb v.1 v.2)
    rintro ⟨a, b⟩ hab; change (3 : ℕ) • a ≠ 0 at hab
    by_cases hb0 : b = 0
    · subst hb0; exact hcycle a hab
    · exact (hcycle (-a) fun h ↦ hab (by simpa [S₀, smul_neg] using h)).trans
        (adj_ind (-a) a 0 b _ hab (fun h ↦ hb0 (congrArg Prod.snd h).symm)
          (Or.inr ⟨neg_add_cancel a, by simpa using hb0⟩))
  have hsupp1 : (G.connectedComponentMk (1, 0)).supp = S₀ᶜ :=
    connectedComponent_supp_eq_of_closed hconn1
      (fun u v hu hadj' hvu ↦ hu ((zmod9_prod_zmod5_closed hadj').mpr hvu)) hmem1
  have hdeg1 : ∀ y ∈ (G.connectedComponentMk (1, 0)).supp, G.degree y = 6 := fun y hy ↦ by
    rw [hsupp1] at hy; change (3 : ℕ) • y.1 ≠ 0 at hy
    have hnbr : G.neighborFinset y = Finset.univ.filter fun z : ZMod 9 × ZMod 5 ↦
        y ≠ z ∧ (((y.1 + z.1 = 3 ∨ y.1 + z.1 = 6) ∧ y.2 + z.2 = 0) ∨
          (y.1 + z.1 = 0 ∧ y.2 + z.2 ≠ 0)) := by
      ext z; rw [SimpleGraph.mem_neighborFinset, poeAddGraph_zmod9_prod_zmod5_adj_iff]
      simp [Finset.mem_filter]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]
    exact (by decide : ∀ w : ZMod 9 × ZMod 5, (3 : ℕ) • w.1 ≠ 0 →
      (Finset.univ.filter fun z : ZMod 9 × ZMod 5 ↦
        w ≠ z ∧ (((w.1 + z.1 = 3 ∨ w.1 + z.1 = 6) ∧ w.2 + z.2 = 0) ∨
          (w.1 + z.1 = 0 ∧ w.2 + z.2 ≠ 0))).card = 6) y hy
  exact ⟨hsupp0, hsupp1, hdeg1⟩

/-- **Erratum 5 counterexample** (`POE_GROUP_WISE.tex`, Section 8 general-`k` theorem,
lines 2222–2224, Intro line 101): on `ZMod 9 × ZMod 5` and `ZMod 45`, `C^{(0)}` has cardinality
`15` and its complement forms `1` connected `6`-regular component of cardinality `30`, whereas
`(3^(2-1)*5^(1-1) : ℚ) / 2 = 3 / 2 ≠ 1` is not an integer. -/
theorem erratum_odd_composite_general_count_counterexample :
    let G := poeAddGraph (ZMod 9 × ZMod 5)
    let H := poeAddGraph (ZMod 45)
    Nat.card (G.connectedComponentMk (0, 0)) = 15 ∧
      Nat.card {x : ZMod 9 × ZMod 5 // x ∉ (G.connectedComponentMk (0, 0)).supp} = 30 ∧
      Nat.card (G.connectedComponentMk (1, 0)) = 30 ∧
      G.connectedComponentMk (1, 0) ≠ G.connectedComponentMk (0, 0) ∧
      (∀ y ∈ (G.connectedComponentMk (1, 0)).supp, G.degree y = 6) ∧
      Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} = 1 ∧
      Nat.card G.ConnectedComponent = 2 ∧
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} = 1 ∧
      Nat.card H.ConnectedComponent = 2 ∧
      ((3 : ℚ) ^ (2 - 1) * (5 : ℚ) ^ (1 - 1)) / 2 = 3 / 2 ∧
      ((3 : ℚ) ^ (2 - 1) * (5 : ℚ) ^ (1 - 1)) / 2 ≠ 1 ∧
      ∀ m : ℤ, (m : ℚ) ≠ ((3 : ℚ) ^ (2 - 1) * (5 : ℚ) ^ (1 - 1)) / 2 := by
  classical
  let G := poeAddGraph (ZMod 9 × ZMod 5); let H := poeAddGraph (ZMod 45)
  let S₀ : Set (ZMod 9 × ZMod 5) := {x | (3 : ℕ) • x.1 = 0}
  obtain ⟨hsupp0, hsupp1, hdeg1⟩ := zmod9_prod_zmod5_components
  have hcard0 : Nat.card (G.connectedComponentMk (0, 0)) = 15 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun x : ZMod 9 × ZMod 5 ↦
          x ∈ (G.connectedComponentMk (0, 0)).supp) =
        Finset.univ.filter fun x : ZMod 9 × ZMod 5 ↦ (3 : ℕ) • x.1 = 0 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hsupp0]; rfl
    change (Finset.univ.filter fun x : ZMod 9 × ZMod 5 ↦
      x ∈ (G.connectedComponentMk (0, 0)).supp).card = 15
    rw [heq]; decide
  have hcomp_card :
      Nat.card {x : ZMod 9 × ZMod 5 // x ∉ (G.connectedComponentMk (0, 0)).supp} = 30 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card,
      ZMod.card, ← Nat.card_eq_fintype_card,
      show Nat.card {x : ZMod 9 × ZMod 5 // x ∈ (G.connectedComponentMk (0, 0)).supp} = 15 from
        hcard0]
  have hcard1 : Nat.card (G.connectedComponentMk (1, 0)) = 30 := by
    rw [← hcomp_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      change x ∈ (G.connectedComponentMk (1, 0)).supp ↔ _; rw [hsupp1, hsupp0]; rfl)
  have hne10 : G.connectedComponentMk (1, 0) ≠ G.connectedComponentMk (0, 0) := fun h ↦ by
    have hm := (ConnectedComponent.mem_supp_iff _ _).mpr h; rw [hsupp0] at hm
    exact (by decide : (3 : ℕ) • (1 : ZMod 9) ≠ 0) hm
  have hcomp_all : ∀ c : G.ConnectedComponent,
      c = G.connectedComponentMk (0, 0) ∨ c = G.connectedComponentMk (1, 0) := fun c ↦ by
    obtain ⟨x, rfl⟩ := c.exists_rep
    by_cases hx : x ∈ S₀
    · exact Or.inl ((ConnectedComponent.mem_supp_iff _ _).mp (hsupp0 ▸ hx))
    · exact Or.inr ((ConnectedComponent.mem_supp_iff _ _).mp (hsupp1 ▸ hx))
  have hG_total : Nat.card G.ConnectedComponent = 2 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      show (Finset.univ : Finset G.ConnectedComponent) =
        {G.connectedComponentMk (0, 0), G.connectedComponentMk (1, 0)} from
        Finset.ext fun c ↦ by simp [hcomp_all c], Finset.card_pair hne10.symm]
  have hG_ne0 : Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} = 1 := by
    have hu : Unique {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} :=
      ⟨⟨⟨G.connectedComponentMk (1, 0), hne10⟩⟩, fun ⟨c, hc⟩ ↦
        Subtype.ext ((hcomp_all c).resolve_left hc)⟩
    exact Nat.card_unique
  let e := poeAddGraphZModProdIso (by decide : Nat.Coprime 9 5)
  have hH_total : Nat.card H.ConnectedComponent = 2 := by
    rw [Nat.card_congr (compEquivOfIso e), hG_total]
  have hH_ne0 : Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} = 1 := by
    rw [← hG_ne0]
    refine Nat.card_congr (Equiv.subtypeEquiv (compEquivOfIso e) fun c ↦ not_congr ?_)
    rw [← poeAddGraphZModProdIso_zero (by decide : Nat.Coprime 9 5), ← compEquivOfIso_mk,
      (compEquivOfIso e).apply_eq_iff_eq]
  have hnot_int : ∀ m : ℤ, (m : ℚ) ≠ ((3 : ℚ) ^ (2 - 1) * (5 : ℚ) ^ (1 - 1)) / 2 := fun m hm ↦ by
    have hm' : (2 * m : ℤ) = 3 := by
      exact_mod_cast (show ((2 * m : ℤ) : ℚ) = ((3 : ℤ) : ℚ) by
        push_cast; rw [show (m : ℚ) = 3 / 2 by simpa using hm]; norm_num)
    omega
  exact ⟨hcard0, hcomp_card, hcard1, hne10, hdeg1, hG_ne0, hG_total, hH_ne0, hH_total,
    by norm_num, by norm_num, hnot_int⟩

end Erratum5

/-! ### 6. Section 5 `n = 1` Boundary Case (`\label{order 2^n}` and Theorem, lines 1036–1061) -/

section Erratum6

/-- **Erratum 6 counterexample** (`POE_GROUP_WISE.tex`, Lemma `\label{order 2^n}`, lines
1036–1038, and Section 5 Theorem, lines 1059–1061): both statements omit `2 ≤ n` and fail at
`n = 1`. On `ZMod 2` (and `Multiplicative (ZMod 2)`), `poeAddGraph (ZMod 2)` is connected and
isomorphic to `K_2`, every vertex has degree `1` (so there are `0` isolated vertices and no
elements of order `4`), there is `1` `K_2` component rather than `(2 ^ 1 - 2) / 2 = 0`, and the
spectrum is `{1, -1}` rather than `{0, 0}` (as given by `{[0]^2, [1]^{2^{1-1}-1}, [-1]^{2^{1-1}-1}}`
at `n = 1`). -/
theorem erratum_cyclic_two_pow_n_eq_one_counterexample :
    let G := poeAddGraph (ZMod 2)
    G.Connected ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) ∧
      (∀ x : ZMod 2, G.degree x = 1) ∧
      (∀ x : ZMod 2, addOrderOf x ≠ 4) ∧
      Nat.card {c : G.ConnectedComponent // Nat.card c = 2} = 1 ∧
      Nat.card {c : G.ConnectedComponent // Nat.card c = 1} = 0 ∧
      (2 ^ 1 - 2) / 2 = 0 ∧
      G.spectrumMultiset = ({1, -1} : Multiset ℝ) ∧
      G.spectrumMultiset ≠
        Multiset.replicate 2 (0 : ℝ) +
          Multiset.replicate (2 ^ (1 - 1) - 1) (1 : ℝ) +
          Multiset.replicate (2 ^ (1 - 1) - 1) (-1 : ℝ) ∧
      (poeGraph (Multiplicative (ZMod 2))).spectrumMultiset = ({1, -1} : Multiset ℝ) := by
  classical
  let G := poeAddGraph (ZMod 2)
  have hconn : G.Connected := poeAddGraph_zmod_two_connected
  have hiso : G ≃g (⊤ : SimpleGraph (Fin 2)) := poeAddGraphZModTwoIsoTop
  have hdeg : ∀ x : ZMod 2, G.degree x = 1 := fun x ↦ by
    rw [iso_degree_eq hiso x]
    generalize hiso x = i
    fin_cases i <;> decide
  have hord : ∀ x : ZMod 2, addOrderOf x ≠ 4 := fun x hx ↦ by
    have hdvd := addOrderOf_dvd_card (x := x)
    rw [ZMod.card, hx] at hdvd
    omega
  have hcomp_card : ∀ c : G.ConnectedComponent, Nat.card c = 2 := fun c ↦ by
    have hsupp : c.supp = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨y, rfl⟩ := c.exists_rep
      exact (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound (hconn x y))
    change Nat.card {x : ZMod 2 // x ∈ c.supp} = 2
    rw [hsupp, Nat.card_congr (Equiv.Set.univ (ZMod 2)), Nat.card_zmod]
  have huniq : ∀ c : G.ConnectedComponent, c = G.connectedComponentMk 0 := fun c ↦ by
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact ConnectedComponent.sound (hconn x 0)
  have hcard2 : Nat.card {c : G.ConnectedComponent // Nat.card c = 2} = 1 := by
    have : Unique {c : G.ConnectedComponent // Nat.card c = 2} :=
      ⟨⟨⟨G.connectedComponentMk 0, hcomp_card _⟩⟩,
        fun ⟨c, _⟩ ↦ Subtype.ext (huniq c)⟩
    exact Nat.card_unique
  have hcard1 : Nat.card {c : G.ConnectedComponent // Nat.card c = 1} = 0 := by
    have : IsEmpty {c : G.ConnectedComponent // Nat.card c = 1} :=
      ⟨fun ⟨c, hc⟩ ↦ by have := hcomp_card c; omega⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  have hspec : G.spectrumMultiset = ({1, -1} : Multiset ℝ) := poeAddGraph_zmod_two_spectrumMultiset
  have hne :
      G.spectrumMultiset ≠
        Multiset.replicate 2 (0 : ℝ) +
          Multiset.replicate (2 ^ (1 - 1) - 1) (1 : ℝ) +
          Multiset.replicate (2 ^ (1 - 1) - 1) (-1 : ℝ) := by
    rw [hspec]
    intro h
    have hmem : (1 : ℝ) ∈ ({1, -1} : Multiset ℝ) := by simp
    rw [h] at hmem
    simp at hmem
  have hmul : (poeGraph (Multiplicative (ZMod 2))).spectrumMultiset = ({1, -1} : Multiset ℝ) :=
    poeGraph_spectrumMultiset_of_mulEquiv_zmod_two (MulEquiv.refl (Multiplicative (ZMod 2)))
  exact ⟨hconn, ⟨hiso⟩, hdeg, hord, hcard2, hcard1, by decide, hspec, hne, hmul⟩

end Erratum6

end Papers.arxiv_2603_19669
