module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25957.GroupRealizations

/-!
# Abelian Realizations of `XGraph (2 ^ m) (2 ^ d - 1)`

This module formalizes Subsection 5.1 introductory formulas and Subsection 5.1.1 of
`arXiv:2609.25957` inside
`namespace Papers.arxiv_2609_25957`, under standard Lean axioms:

1. **Order and edge counts of `XGraph (2 ^ m) (2 ^ d - 1)`**: vertex count `2 ^ (m + d) - 1`
   and edge count `2 ^ (m - 1) * (2 ^ d - 1) * (2 ^ (m + d) - 1)` for `1 ≤ m, d`.
2. **Canonical abelian realization family `AbelianModel d b`**:
   `(Fin d → Multiplicative (ZMod 4)) × (Fin b → Multiplicative (ZMod 2))` ($\mathbb{Z}_4^d
   \times \mathbb{Z}_2^b$), its order `4 ^ d * 2 ^ b = 2 ^ (2 * d + b)`, exponent `4` for
   `1 ≤ d`, `2`-torsion subgroup `{x | x ^ 2 = 1}` of order `2 ^ (d + b)` and index `2 ^ d`,
   and realization `IsPoeComplRealization (AbelianModel d (m - d)) (XGraph (2 ^ m) (2 ^ d - 1))`
   for `1 ≤ d ≤ m`.
3. **Classification of finite abelian groups of exponent `4`**: derived directly from
   `CommGroup.nonempty_mulEquiv_invariantFactors` and
   `CommGroup.isInvariantFactorChain_invariantFactors`, together with parameter uniqueness
   `AbelianModel d₁ b₁ ≃* AbelianModel d₂ b₂ ↔ d₁ = d₂ ∧ b₁ = b₂`.
4. **Theorem `\label{abelian_realization}`**: `XGraph (2 ^ m) (2 ^ d - 1)` admits an abelian
   realization if and only if `1 ≤ d ≤ m`, and any finite abelian realization is isomorphic to
   `AbelianModel d (m - d)`.

## Main declarations

- `Papers.arxiv_2609_25957.card_XVertex_two_pow`,
  `Papers.arxiv_2609_25957.card_edgeFinset_XGraph_two_pow`.
- `Papers.arxiv_2609_25957.AbelianModel`,
  `Papers.arxiv_2609_25957.natCard_abelianModel`,
  `Papers.arxiv_2609_25957.natCard_abelianModel_eq_two_pow`,
  `Papers.arxiv_2609_25957.exponent_abelianModel`,
  `Papers.arxiv_2609_25957.sq_eq_one_abelianModel_iff`,
  `Papers.arxiv_2609_25957.involutionSubgroup_abelianModel`,
  `Papers.arxiv_2609_25957.isPoeComplRealization_abelianModel`.
- `Papers.arxiv_2609_25957.commGroup_exponent_four_nonempty_mulEquiv`,
  `Papers.arxiv_2609_25957.natCard_abelianModel_sq_eq_one_and_index`,
  `Papers.arxiv_2609_25957.nonempty_mulEquiv_abelianModel_iff`.
- `Papers.arxiv_2609_25957.abelian_realization_unique`,
  `Papers.arxiv_2609_25957.abelian_realization`,
  `Papers.arxiv_2609_25957.abelian_realization_iff_and_unique`.

## Source correspondence

`Integral_graph.tex`, Subsection 5.1 (lines 631–671):
- Vertex and edge count formulas (line 633): `card_XVertex_two_pow`,
  `card_edgeFinset_XGraph_two_pow`.
- Theorem `\label{abelian_realization}` (lines 638–670): `abelian_realization_unique`,
  `abelian_realization`, `abelian_realization_iff_and_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

/-! ### 1. Vertex and Edge Formulas for `XGraph (2 ^ m) (2 ^ d - 1)` -/

section TwoPowFormulas

private lemma two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  calc
    2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm

private lemma even_two_pow {m : ℕ} (hm : 1 ≤ m) : Even (2 ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_add, pow_one, even_iff_two_dvd]
  exact dvd_mul_left 2 (2 ^ k)

private lemma one_le_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) : 1 ≤ 2 ^ d - 1 := by
  have h2 : 2 ≤ 2 ^ d := two_le_two_pow hd
  omega

/-- Vertex count of `XGraph (2 ^ m) (2 ^ d - 1)` for `1 ≤ m` and `1 ≤ d`:
`|V(X_{2^m, 2^d - 1})| = 2 ^ (m + d) - 1`. -/
theorem card_XVertex_two_pow {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    Fintype.card (XVertex (2 ^ m) (2 ^ d - 1)) = 2 ^ (m + d) - 1 := by
  have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
  rw [card_XVertex (two_le_two_pow hm) (even_two_pow hm), Nat.sub_add_cancel (by omega),
    mul_comm, ← pow_add]

/-- Twice the edge count of `XGraph (2 ^ m) (2 ^ d - 1)` for `1 ≤ m` and `1 ≤ d`. -/
theorem two_mul_card_edgeFinset_XGraph_two_pow {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    2 * (XGraph (2 ^ m) (2 ^ d - 1)).edgeFinset.card =
      2 ^ m * (2 ^ d - 1) * (2 ^ (m + d) - 1) := by
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  rw [two_mul_card_edgeFinset_XGraph (two_le_two_pow hm) (even_two_pow hm)
    (one_le_two_pow_sub_one hd), Nat.sub_add_cancel h2d, mul_comm (2 ^ d) (2 ^ m), ← pow_add,
    mul_comm (2 ^ d - 1) (2 ^ m)]

/-- Edge count of `XGraph (2 ^ m) (2 ^ d - 1)` for `1 ≤ m` and `1 ≤ d`:
`|E(X_{2^m, 2^d - 1})| = 2 ^ (m - 1) * (2 ^ d - 1) * (2 ^ (m + d) - 1)`. -/
theorem card_edgeFinset_XGraph_two_pow {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (XGraph (2 ^ m) (2 ^ d - 1)).edgeFinset.card =
      2 ^ (m - 1) * (2 ^ d - 1) * (2 ^ (m + d) - 1) := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
  have htwo := two_mul_card_edgeFinset_XGraph_two_pow hm hd
  have htwo' : 2 * (XGraph (2 ^ m) (2 ^ d - 1)).edgeFinset.card =
      2 * (2 ^ (m - 1) * (2 ^ d - 1) * (2 ^ (m + d) - 1)) := by
    rw [htwo, hpow]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) htwo'

end TwoPowFormulas

/-! ### 2. Canonical Abelian Family `AbelianModel d b` -/

section AbelianModelAPI

/-- Canonical finite abelian `2`-group model `ℤ₄^d × ℤ₂^b` written multiplicatively. -/
abbrev AbelianModel (d b : ℕ) : Type :=
  (Fin d → Multiplicative (ZMod 4)) × (Fin b → Multiplicative (ZMod 2))

/-- Order of `AbelianModel d b` in base `4` and `2`: `4 ^ d * 2 ^ b`. -/
theorem natCard_abelianModel (d b : ℕ) :
    Nat.card (AbelianModel d b) = 4 ^ d * 2 ^ b := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  have hc4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hc2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hc4, hc2]

/-- Order of `AbelianModel d b` as a power of `2`: `2 ^ (2 * d + b)`. -/
theorem natCard_abelianModel_eq_two_pow (d b : ℕ) :
    Nat.card (AbelianModel d b) = 2 ^ (2 * d + b) := by
  rw [natCard_abelianModel, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]

/-- `Fintype.card` of `AbelianModel d b` equals `2 ^ (2 * d + b)`. -/
theorem fintypeCard_abelianModel (d b : ℕ) :
    Fintype.card (AbelianModel d b) = 2 ^ (2 * d + b) := by
  rw [← Nat.card_eq_fintype_card, natCard_abelianModel_eq_two_pow]

private lemma zmod_four_pow_four_eq_one (a : Multiplicative (ZMod 4)) : a ^ 4 = 1 := by
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
  change (4 : ZMod 4) * a.toAdd = 0
  rw [show (4 : ZMod 4) = 0 by decide, zero_mul]

private lemma zmod_two_sq_eq_one (a : Multiplicative (ZMod 2)) : a ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
  change (2 : ZMod 2) * a.toAdd = 0
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Every element of `AbelianModel d b` satisfies `x ^ 4 = 1`. -/
theorem pow_four_eq_one_abelianModel (d b : ℕ) (x : AbelianModel d b) : x ^ 4 = 1 := by
  ext i
  · exact zmod_four_pow_four_eq_one (x.1 i)
  · have h2 : (x.2 i) ^ 2 = 1 := zmod_two_sq_eq_one (x.2 i)
    calc
      (x.2 i) ^ 4 = ((x.2 i) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [h2, one_pow]

/-- When `1 ≤ d`, `AbelianModel d b` has exponent `4`. -/
theorem exponent_abelianModel {d : ℕ} (hd : 1 ≤ d) (b : ℕ) :
    Monoid.exponent (AbelianModel d b) = 4 := by
  have hdvd : Monoid.exponent (AbelianModel d b) ∣ 4 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_four_eq_one_abelianModel d b)
  let i₀ : Fin d := ⟨0, hd⟩
  let u : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let g : AbelianModel d b := (fun i ↦ if i = i₀ then u else 1, 1)
  have hu_ord : orderOf u = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hg_dvd : 4 ∣ orderOf g := by
    conv_lhs => rw [← hu_ord]
    rw [orderOf_dvd_iff_pow_eq_one]
    let proj : AbelianModel d b →* Multiplicative (ZMod 4) :=
      (Pi.evalMonoidHom (fun _ : Fin d ↦ Multiplicative (ZMod 4)) i₀).comp (MonoidHom.fst _ _)
    have hproj : proj g = u := by simp [proj, g]
    rw [← hproj, ← map_pow, pow_orderOf_eq_one, map_one]
  have h4_dvd : 4 ∣ Monoid.exponent (AbelianModel d b) :=
    hg_dvd.trans (Monoid.order_dvd_exponent g)
  exact Nat.dvd_antisymm hdvd h4_dvd

/-- Explicit characterization of elements satisfying `x ^ 2 = 1` in `AbelianModel d b`. -/
theorem sq_eq_one_abelianModel_iff (d b : ℕ) (x : AbelianModel d b) :
    x ^ 2 = 1 ↔ ∀ i : Fin d, (x.1 i).toAdd = 0 ∨ (x.1 i).toAdd = 2 := by
  have h2 : ∀ j : Fin b, (x.2 j) ^ 2 = 1 := fun j ↦ zmod_two_sq_eq_one (x.2 j)
  have hz4 : ∀ z : ZMod 4, (2 : ZMod 4) * z = 0 ↔ z = 0 ∨ z = 2 := by decide
  have hiff : ∀ a : Multiplicative (ZMod 4),
      a ^ 2 = 1 ↔ a.toAdd = 0 ∨ a.toAdd = 2 := by
    intro a
    rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_pow, toAdd_one, nsmul_eq_mul,
      Nat.cast_ofNat]
    exact hz4 a.toAdd
  constructor
  · intro hx i
    have hxi : (x.1 i) ^ 2 = 1 := congrFun (congrArg Prod.fst hx) i
    exact (hiff (x.1 i)).mp hxi
  · intro hx
    ext i
    · exact (hiff (x.1 i)).mpr (hx i)
    · exact h2 i

/-- In any commutative group, the set `{x : G | x ^ 2 = 1}` is closed under multiplication. -/
private lemma sq_mul_eq_one_of_comm {G : Type*} [CommGroup G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) : (x * y) ^ 2 = 1 := by
  rw [mul_pow, hx, hy, one_mul]

/-- Cardinality of `{x : AbelianModel d b // x ^ 2 = 1}` is `2 ^ (d + b)`. -/
theorem natCard_sq_eq_one_abelianModel (d b : ℕ) :
    Nat.card {x : AbelianModel d b // x ^ 2 = 1} = 2 ^ (d + b) := by
  let e : {x : AbelianModel d b // x ^ 2 = 1} ≃ (Fin d → Bool) × (Fin b → ZMod 2) :=
    { toFun := fun x ↦
        (fun i ↦ decide ((x.1.1 i).toAdd = 2), fun j ↦ (x.1.2 j).toAdd)
      invFun := fun p ↦
        ⟨(fun i ↦ Multiplicative.ofAdd (if p.1 i then 2 else 0),
          fun j ↦ Multiplicative.ofAdd (p.2 j)),
         (sq_eq_one_abelianModel_iff d b _).mpr fun i ↦ by
           cases hi : p.1 i <;> simp [hi]⟩
      left_inv := fun ⟨⟨f, g⟩, hx⟩ ↦ by
        have hx' := (sq_eq_one_abelianModel_iff d b ⟨f, g⟩).mp hx
        apply Subtype.ext
        ext i
        · apply Multiplicative.toAdd.injective
          rcases hx' i with h0 | h2
          · simp [h0, show (0 : ZMod 4) ≠ 2 by decide]
          · simp [h2]
        · rfl
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        ext i
        · cases hi : p₁ i <;> simp [hi, show (0 : ZMod 4) ≠ 2 by decide]
        · rfl }
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    hbool, Nat.card_zmod, pow_add]

/-- The involution count of `AbelianModel d b` is `2 ^ (d + b) - 1`. -/
theorem involutionCount_abelianModel (d b : ℕ) :
    involutionCount (AbelianModel d b) = 2 ^ (d + b) - 1 := by
  have h := card_sq_eq_one_eq_succ_involutionCount (AbelianModel d b)
  rw [natCard_sq_eq_one_abelianModel] at h
  omega

/-- The `2`-torsion set `{x : AbelianModel d b | x ^ 2 = 1}` is a subgroup of order
`2 ^ (d + b)` and index `2 ^ d`. -/
theorem involutionSubgroup_abelianModel (d b : ℕ) :
    ∃ H : Subgroup (AbelianModel d b),
      (H : Set (AbelianModel d b)) = {x : AbelianModel d b | x ^ 2 = 1} ∧
        Nat.card ↥H = 2 ^ (d + b) ∧ H.index = 2 ^ d := by
  let H := involutionSubgroup (AbelianModel d b) sq_mul_eq_one_of_comm
  have he : ↥H ≃ {x : AbelianModel d b // x ^ 2 = 1} :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card ↥H = 2 ^ (d + b) := by
    rw [Nat.card_congr he, natCard_sq_eq_one_abelianModel]
  refine ⟨H, involutionSubgroup_def _ _, hcard, ?_⟩
  have hmul := H.card_mul_index
  rw [hcard, natCard_abelianModel_eq_two_pow] at hmul
  have hpow : 2 ^ (2 * d + b) = 2 ^ (d + b) * 2 ^ d := by
    rw [← pow_add, show d + b + d = 2 * d + b by ring]
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow (d + b) 2 (by decide)) hmul

/-- Forward direction of `\label{abelian_realization}`: when `1 ≤ d ≤ m`, `AbelianModel d (m - d)`
realizes `XGraph (2 ^ m) (2 ^ d - 1)`. -/
theorem isPoeComplRealization_abelianModel {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    IsPoeComplRealization (AbelianModel d (m - d)) (XGraph (2 ^ m) (2 ^ d - 1)) := by
  obtain ⟨H, hH, hcardH, hidxH⟩ := involutionSubgroup_abelianModel d (m - d)
  have hsum : d + (m - d) = m := by omega
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  rw [hsum] at hcardH
  have hexp : Monoid.exponent (AbelianModel d (m - d)) = 4 := exponent_abelianModel hd (m - d)
  have hidx' : H.index = (2 ^ d - 1) + 1 := by omega
  exact (exact_characterization (two_le_two_pow hm) (even_two_pow hm)
    (one_le_two_pow_sub_one hd) (AbelianModel d (m - d))).mpr ⟨hexp, H, hH, hcardH, hidx'⟩

end AbelianModelAPI

/-! ### 3. Classification of Finite Abelian Groups of Exponent `4` -/

section Classification

private lemma zmod_ringEquivCongr_trans_apply {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : ZMod a) : ZMod.ringEquivCongr h2 (ZMod.ringEquivCongr h1 x) =
      ZMod.ringEquivCongr (h1.trans h2) x := by
  subst h1 h2
  simp

private lemma pi_zmod_ringEquivCongr_cast {ι : Type*} (w : ι → ℕ) (f : ∀ i, ZMod (w i))
    {i j : ι} (hij : i = j) {k : ℕ} (hik : w i = k) (hkj : k = w j) :
    ZMod.ringEquivCongr hkj (ZMod.ringEquivCongr hik (f i)) = f j := by
  subst hij hik
  simp

/-- Every finite abelian group of exponent `4` is isomorphic to `AbelianModel a b` for some
`a ≥ 1` and `b ≥ 0`, proved via `CommGroup.invariantFactors`. -/
theorem commGroup_exponent_four_nonempty_mulEquiv {G : Type*} [CommGroup G] [Finite G]
    (hexp : Monoid.exponent G = 4) :
    ∃ a b : ℕ, 1 ≤ a ∧ Nonempty (G ≃* AbelianModel a b) := by
  classical
  let d : List ℕ := CommGroup.invariantFactors G
  have hd_chain : AddCommGroup.IsInvariantFactorChain d :=
    CommGroup.isInvariantFactorChain_invariantFactors G
  obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors G
  have hne : d ≠ [] := by
    intro hnil
    have hsub : Subsingleton G := CommGroup.invariantFactors_eq_nil_iff.mp hnil
    have hexp1 : Monoid.exponent G = 1 := Monoid.exp_eq_one_of_subsingleton
    omega
  have hlast_eq : d.getLast hne = 4 := by
    rw [CommGroup.getLast_invariantFactors_eq_exponent hne, hexp]
  have hd_two_or_four : ∀ i : Fin d.length, d[i] = 2 ∨ d[i] = 4 := by
    intro i
    have hgt1 : 1 < d[i] := hd_chain.one_lt (List.getElem_mem i.2)
    have hdvd : d[i] ∣ 4 := hlast_eq ▸ hd_chain.dvd_getLast hne (List.getElem_mem i.2)
    have hle4 : d[i] ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : d[i] = 2 ∨ d[i] = 3 ∨ d[i] = 4) with h2 | h3 | h4
    · exact Or.inl h2
    · exfalso
      rw [h3] at hdvd
      norm_num at hdvd
    · exact Or.inr h4
  let a : ℕ := Fintype.card {i : Fin d.length // d[i] = 4}
  let b : ℕ := Fintype.card {i : Fin d.length // d[i] = 2}
  have ha_pos : 1 ≤ a := by
    have hlen_pos : 0 < d.length := List.length_pos_iff.mpr hne
    let ilast : Fin d.length := ⟨d.length - 1, Nat.sub_lt hlen_pos zero_lt_one⟩
    have hilast : d[ilast] = 4 := by
      change d[d.length - 1] = 4
      rw [← List.getLast_eq_getElem hne, hlast_eq]
    have hne4 : Nonempty {i : Fin d.length // d[i] = 4} := ⟨⟨ilast, hilast⟩⟩
    exact Fintype.card_pos
  let e₄ : Fin a ≃ {i : Fin d.length // d[i] = 4} := (Fintype.equivFin _).symm
  let e₂ : Fin b ≃ {i : Fin d.length // d[i] = 2} := (Fintype.equivFin _).symm
  let e_split : (∀ i : Fin d.length, Multiplicative (ZMod d[i])) ≃* AbelianModel a b :=
    { toFun := fun f ↦
        (fun j ↦ Multiplicative.ofAdd (ZMod.ringEquivCongr (e₄ j).2 (f (e₄ j).1).toAdd),
         fun k ↦ Multiplicative.ofAdd (ZMod.ringEquivCongr (e₂ k).2 (f (e₂ k).1).toAdd))
      invFun := fun p i ↦
        if h4 : d[i] = 4 then
          Multiplicative.ofAdd (ZMod.ringEquivCongr h4.symm (p.1 (e₄.symm ⟨i, h4⟩)).toAdd)
        else
          let h2 : d[i] = 2 := (hd_two_or_four i).resolve_right h4
          Multiplicative.ofAdd (ZMod.ringEquivCongr h2.symm (p.2 (e₂.symm ⟨i, h2⟩)).toAdd)
      left_inv := fun f ↦ by
        ext i
        by_cases h4 : d[i] = 4
        · simp only [h4, ↓reduceDIte, toAdd_ofAdd]
          have hsub : e₄ (e₄.symm ⟨i, h4⟩) = ⟨i, h4⟩ := e₄.apply_symm_apply ⟨i, h4⟩
          have hidx : (e₄ (e₄.symm ⟨i, h4⟩)).1 = i := congrArg Subtype.val hsub
          exact pi_zmod_ringEquivCongr_cast (fun r ↦ d[r]) (fun r ↦ (f r).toAdd) hidx _ _
        · have h2 : d[i] = 2 := (hd_two_or_four i).resolve_right h4
          simp only [h4, ↓reduceDIte, toAdd_ofAdd]
          have hsub : e₂ (e₂.symm ⟨i, h2⟩) = ⟨i, h2⟩ := e₂.apply_symm_apply ⟨i, h2⟩
          have hidx : (e₂ (e₂.symm ⟨i, h2⟩)).1 = i := congrArg Subtype.val hsub
          exact pi_zmod_ringEquivCongr_cast (fun r ↦ d[r]) (fun r ↦ (f r).toAdd) hidx _ _
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        ext j
        · have hj4 : d[(e₄ j).1] = 4 := (e₄ j).2
          simp only [hj4, ↓reduceDIte, toAdd_ofAdd]
          have hj : e₄.symm ⟨(e₄ j).1, hj4⟩ = j := by
            have hsub : (⟨(e₄ j).1, hj4⟩ : {i : Fin d.length // d[i] = 4}) = e₄ j :=
              Subtype.ext rfl
            rw [hsub, e₄.symm_apply_apply]
          rw [zmod_ringEquivCongr_trans_apply, hj]
          simp
        · have hk2 : d[(e₂ j).1] = 2 := (e₂ j).2
          have hk4 : d[(e₂ j).1] ≠ 4 := by rw [hk2]; decide
          simp only [hk4, ↓reduceDIte, toAdd_ofAdd]
          have hk : e₂.symm ⟨(e₂ j).1, hk2⟩ = j := by
            have hsub : (⟨(e₂ j).1, hk2⟩ : {i : Fin d.length // d[i] = 2}) = e₂ j :=
              Subtype.ext rfl
            rw [hsub, e₂.symm_apply_apply]
          rw [zmod_ringEquivCongr_trans_apply, hk]
          simp
      map_mul' := fun f g ↦ by
        ext j <;> simp [map_add] }
  exact ⟨a, b, ha_pos, ⟨e.trans e_split⟩⟩

/-- If `G ≃* AbelianModel a b` for a commutative group `G`, then `{x : G | x ^ 2 = 1}` is a
subgroup of `G` with `Nat.card ↥H = 2 ^ (a + b)` and `H.index = 2 ^ a`. -/
theorem natCard_abelianModel_sq_eq_one_and_index {G : Type*} [CommGroup G] {a b : ℕ}
    (e : G ≃* AbelianModel a b) :
    ∃ H : Subgroup G,
      (H : Set G) = {x : G | x ^ 2 = 1} ∧
        Nat.card ↥H = 2 ^ (a + b) ∧ H.index = 2 ^ a := by
  let H : Subgroup G := involutionSubgroup G sq_mul_eq_one_of_comm
  have he : ↥H ≃ {y : AbelianModel a b // y ^ 2 = 1} :=
    { toFun := fun x ↦ ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        change (e.symm y.1) ^ 2 = 1
        rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hcardH : Nat.card ↥H = 2 ^ (a + b) := by
    rw [Nat.card_congr he, natCard_sq_eq_one_abelianModel]
  refine ⟨H, involutionSubgroup_def G sq_mul_eq_one_of_comm, hcardH, ?_⟩
  have hmul := H.card_mul_index
  have hcardG : Nat.card G = 2 ^ (2 * a + b) := by
    rw [Nat.card_congr e.toEquiv, natCard_abelianModel_eq_two_pow]
  rw [hcardH, hcardG] at hmul
  have hpow : 2 ^ (2 * a + b) = 2 ^ (a + b) * 2 ^ a := by
    rw [← pow_add, show a + b + a = 2 * a + b by ring]
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow (a + b) 2 (by decide)) hmul

/-- Two canonical abelian models `AbelianModel d₁ b₁` and `AbelianModel d₂ b₂` are isomorphic
if and only if `d₁ = d₂` and `b₁ = b₂`. -/
theorem nonempty_mulEquiv_abelianModel_iff {d₁ b₁ d₂ b₂ : ℕ} :
    Nonempty (AbelianModel d₁ b₁ ≃* AbelianModel d₂ b₂) ↔ d₁ = d₂ ∧ b₁ = b₂ := by
  constructor
  · rintro ⟨e⟩
    have hcard : Nat.card (AbelianModel d₁ b₁) = Nat.card (AbelianModel d₂ b₂) :=
      Nat.card_congr e.toEquiv
    rw [natCard_abelianModel_eq_two_pow, natCard_abelianModel_eq_two_pow] at hcard
    have h2 : 2 * d₁ + b₁ = 2 * d₂ + b₂ :=
      Nat.pow_right_injective (by decide : 1 < 2) hcard
    have he_sq : {x : AbelianModel d₁ b₁ // x ^ 2 = 1} ≃
        {y : AbelianModel d₂ b₂ // y ^ 2 = 1} :=
      { toFun := fun x ↦ ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
        invFun := fun y ↦ ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    have hsq : Nat.card {x : AbelianModel d₁ b₁ // x ^ 2 = 1} =
        Nat.card {y : AbelianModel d₂ b₂ // y ^ 2 = 1} := Nat.card_congr he_sq
    rw [natCard_sq_eq_one_abelianModel, natCard_sq_eq_one_abelianModel] at hsq
    have h1 : d₁ + b₁ = d₂ + b₂ := Nat.pow_right_injective (by decide : 1 < 2) hsq
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨MulEquiv.refl _⟩

end Classification

/-! ### 4. Theorem `\label{abelian_realization}` -/

section AbelianRealization

/-- Uniqueness & parameter bound in Theorem `\label{abelian_realization}`: if a finite
commutative group `G` realizes `XGraph (2 ^ m) (2 ^ d - 1)` (`1 ≤ m, d`), then `d ≤ m` and
`G ≃* AbelianModel d (m - d)`. -/
theorem abelian_realization_unique {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {G : Type*} [CommGroup G] [Finite G]
    (hreal : IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) :
    d ≤ m ∧ Nonempty (G ≃* AbelianModel d (m - d)) := by
  obtain ⟨_, hexp, H, hH, hcardH, hidxH⟩ :=
    converse_realization (two_le_two_pow hm) (even_two_pow hm) (one_le_two_pow_sub_one hd) hreal
  obtain ⟨a, b, _, ⟨e⟩⟩ := commGroup_exponent_four_nonempty_mulEquiv hexp
  obtain ⟨H', hH', hcardH', hidxH'⟩ := natCard_abelianModel_sq_eq_one_and_index e
  have hHH' : H = H' := SetLike.coe_injective (hH.trans hH'.symm)
  subst hHH'
  have hpow_idx : 2 ^ a = 2 ^ d := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    omega
  have had : a = d := Nat.pow_right_injective (by decide : 1 < 2) hpow_idx
  have hpow_card : 2 ^ (a + b) = 2 ^ m := hcardH'.symm.trans hcardH
  have habm : a + b = m := Nat.pow_right_injective (by decide : 1 < 2) hpow_card
  have hdm : d ≤ m := by omega
  have hb : b = m - d := by omega
  subst had hb
  exact ⟨hdm, ⟨e⟩⟩

/-- Two finite commutative groups in arbitrary universes realizing `XGraph (2 ^ m) (2 ^ d - 1)`
(`1 ≤ m, d`) are multiplicatively isomorphic. -/
theorem abelian_realization_mulEquiv.{u, v} {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {G₁ : Type u} [CommGroup G₁] [Finite G₁]
    {G₂ : Type v} [CommGroup G₂] [Finite G₂]
    (h₁ : IsPoeComplRealization G₁ (XGraph (2 ^ m) (2 ^ d - 1)))
    (h₂ : IsPoeComplRealization G₂ (XGraph (2 ^ m) (2 ^ d - 1))) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨_, ⟨e₁⟩⟩ := abelian_realization_unique hm hd h₁
  obtain ⟨_, ⟨e₂⟩⟩ := abelian_realization_unique hm hd h₂
  exact ⟨e₁.trans e₂.symm⟩

/-- Universe-polymorphic existence equivalence for abelian realizations of
`XGraph (2 ^ m) (2 ^ d - 1)`. -/
theorem abelian_realization_exists_iff.{u} {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
      IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ↔ d ≤ m := by
  constructor
  · rintro ⟨G, _, _, hreal⟩
    exact (abelian_realization_unique hm hd hreal).1
  · intro hdm
    have hreal : IsPoeComplRealization (AbelianModel d (m - d))
        (XGraph (2 ^ m) (2 ^ d - 1)) :=
      isPoeComplRealization_abelianModel hm hd hdm
    obtain ⟨G', hGrp, hFin, ⟨e⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{0, u} (AbelianModel d (m - d))
    let hComm : CommGroup G' :=
      { hGrp with mul_comm := fun x y ↦ e.symm.injective (by simp [mul_comm]) }
    exact ⟨G', hComm, hFin, hreal.of_mulEquiv e⟩

/-- Theorem `\label{abelian_realization}`: `XGraph (2 ^ m) (2 ^ d - 1)` admits an abelian
realization if and only if `1 ≤ d ≤ m`. -/
theorem abelian_realization.{u} {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
      IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ↔ d ≤ m :=
  abelian_realization_exists_iff.{u} hm hd

/-- Bundled existence, uniqueness up to `≃*` across arbitrary finite `CommGroup`s, and
`1 ≤ d ≤ m` equivalence matching Theorem `\label{abelian_realization}`. -/
theorem abelian_realization_iff_and_unique.{u} {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ((∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
        IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ↔ d ≤ m) ∧
      (d ≤ m → IsPoeComplRealization (AbelianModel d (m - d))
        (XGraph (2 ^ m) (2 ^ d - 1))) ∧
      (∀ (G : Type u) [CommGroup G] [Finite G],
        IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) →
          d ≤ m ∧ Nonempty (G ≃* AbelianModel d (m - d))) ∧
      (∀ (G₁ G₂ : Type u) [CommGroup G₁] [Finite G₁] [CommGroup G₂] [Finite G₂],
        IsPoeComplRealization G₁ (XGraph (2 ^ m) (2 ^ d - 1)) →
        IsPoeComplRealization G₂ (XGraph (2 ^ m) (2 ^ d - 1)) →
          Nonempty (G₁ ≃* G₂)) :=
  ⟨abelian_realization_exists_iff.{u} hm hd,
   fun hdm ↦ isPoeComplRealization_abelianModel hm hd hdm,
   fun _ _ _ hreal ↦ abelian_realization_unique hm hd hreal,
   fun _ _ _ _ _ _ h₁ h₂ ↦ abelian_realization_mulEquiv hm hd h₁ h₂⟩

/-- Concrete sharpness witness: `XGraph 2 3` (`m = 1, d = 2`) admits no abelian realization
(even though it is realized non-abelianly by `QuaternionGroup 2`). -/
theorem not_exists_commGroup_realization_xGraph_two_three.{u} :
    ¬ ∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
      IsPoeComplRealization G (XGraph 2 3) := by
  rintro ⟨G, _, _, hreal⟩
  have hle : (2 : ℕ) ≤ 1 :=
    (abelian_realization.{u} (m := 1) (d := 2) (by decide) (by decide)).mp
      ⟨G, inferInstance, inferInstance, hreal⟩
  omega

/-- Concrete realization witness: `AbelianModel 1 1` (`ℤ₄ × ℤ₂`) realizes `XGraph 4 1`. -/
theorem isPoeComplRealization_abelianModel_one_one :
    IsPoeComplRealization (AbelianModel 1 1) (XGraph 4 1) := by
  simpa using isPoeComplRealization_abelianModel (m := 2) (d := 1) (by decide) (by decide)
    (by decide)

end AbelianRealization

end Papers.arxiv_2609_25957
