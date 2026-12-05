module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Basic
public import Papers.arxiv_2601_19775.GridGadgets

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Realizability Construction, Parameters, and Isomorphism Invariance (Section 2.3)

Formalizes the isomorphism invariance results, descending gadget parameter recurrence, and the
graph construction `realizabilityGraph` from Section 2.3 of Bjorkman–English–Koch
(`Cost-Benefit Analysis for PMU Placement in Power Grids`):

- **Isomorphism invariance**: `Iso.pmuCostSize_eq` and `Iso.isUsefulSize_iff`.
- **Descending gadget parameters**: `ceilDiv`, `realizabilityParam`, `halfParam`, and the strict
  inequalities (4) and (5) for all `1 ≤ s`.
- **Realizability graph**: `baseStarClique s`, `affixPrefix s`, and `realizabilityGraph s R` built
  via `multiAffixGrid`, together with the vertex-count upper bound (3)
  (`card_realizabilityGraph_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Graph Isomorphism Invariance of Useful Sizes -/

section IsoInvariance

/-- Graph isomorphisms preserve `pmuCost` under mapping vertex finsets. -/
theorem Iso.pmuCost_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) (β : ℝ) :
    pmuCost H (S.map e.toEquiv.toEmbedding) β = pmuCost G S β := by
  rw [pmuCost_apply, pmuCost_apply, Finset.card_map, Fintype.card_congr e.toEquiv]
  simp only [Finset.coe_map, Equiv.coe_toEmbedding]
  rw [show (⇑e.toEquiv '' (S : Set V)) = e '' (S : Set V) from rfl,
    ← e.powerDomClosure (S : Set V), Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve and reflect `IsBetaBest` under mapping vertex finsets. -/
theorem Iso.isBetaBest_map_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (β : ℝ) (S : Finset V) :
    IsBetaBest H β (S.map e.toEquiv.toEmbedding) ↔ IsBetaBest G β S := by
  simp only [isBetaBest_iff]
  refine ⟨fun h S' ↦ ?_, fun h T ↦ ?_⟩
  · have h1 := h (S'.map e.toEquiv.toEmbedding)
    rwa [Iso.pmuCost_map e S β, Iso.pmuCost_map e S' β] at h1
  · have hT : (T.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = T := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
    have h1 := h (T.map e.symm.toEquiv.toEmbedding)
    rw [← Iso.pmuCost_map e S β, ← Iso.pmuCost_map e (T.map e.symm.toEquiv.toEmbedding) β,
      hT] at h1
    exact h1

/-- Graph isomorphisms preserve and reflect `IsUsefulSet` under mapping vertex finsets. -/
theorem Iso.isUsefulSet_map_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    IsUsefulSet H (S.map e.toEquiv.toEmbedding) ↔ IsUsefulSet G S := by
  simp only [isUsefulSet_iff, Iso.isBetaBest_map_iff e]

/-- Graph isomorphisms preserve `pmuCostSize`. -/
theorem Iso.pmuCostSize_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (β : ℝ) :
    pmuCostSize H k β = pmuCostSize G k β := by
  rw [pmuCostSize_apply, pmuCostSize_apply, Nat.card_congr e.toEquiv,
    e.powerDomMaxObs_eq k]

/-- Graph isomorphisms preserve and reflect `IsUsefulSize`. -/
theorem Iso.isUsefulSize_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsUsefulSize H k ↔ IsUsefulSize G k := by
  simp only [isUsefulSize_iff_exists_forall_pmuCostSize_le, e.powerDomNumber_eq,
    Iso.pmuCostSize_eq e]

end IsoInvariance

/-! ### 2. Ceiling Division and Descending Gadget Parameters -/

section RealizabilityParameters

/-- Natural-number ceiling division `⌈a / b⌉` defined as `(a + b - 1) / b`. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Definitional expansion of `ceilDiv`. -/
theorem ceilDiv_def : ceilDiv = fun a b : ℕ ↦ (a + b - 1) / b := by
  rfl

/-- Evaluation formula for `ceilDiv`. -/
@[simp]
theorem ceilDiv_apply (a b : ℕ) : ceilDiv a b = (a + b - 1) / b := by
  rfl

/-- Ceiling division satisfies `a ≤ b * ceilDiv a b` whenever `0 < b`. -/
theorem le_mul_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  rw [ceilDiv_apply]
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  omega

/-- Ceiling division is monotone in the numerator. -/
theorem ceilDiv_mono {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂) : ceilDiv a₁ b ≤ ceilDiv a₂ b := by
  rw [ceilDiv_apply, ceilDiv_apply]
  exact Nat.div_le_div_right (by omega)

private def realizabilityParamSum (s : ℕ) (R : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    realizabilityParamSum s R d +
      if s - d ∈ R.erase 0 then
        2 * ceilDiv (63 * s ^ 4 + (4 * s ^ 2 + s) * realizabilityParamSum s R d) (4 * s + 1)
      else 0

private def realizabilityParamDesc (s : ℕ) (R : Finset ℕ) (d : ℕ) : ℕ :=
  if s - d ∈ R.erase 0 then
    2 * ceilDiv (63 * s ^ 4 + (4 * s ^ 2 + s) * realizabilityParamSum s R d) (4 * s + 1)
  else 0

/-- Descending grid-gadget parameter `x_i` for `i ≤ s`, defined as
`2 * ceilDiv (63 * s^4 + (4 * s^2 + s) * ∑ t ∈ Ioc i s, x_t) (4 * s + 1)` when `i ∈ R \ {0}`,
and `0` otherwise. -/
def realizabilityParam (s : ℕ) (R : Finset ℕ) (i : ℕ) : ℕ :=
  if i ≤ s then realizabilityParamDesc s R (s - i) else 0

private lemma realizabilityParamSum_succ (s : ℕ) (R : Finset ℕ) (d : ℕ) :
    realizabilityParamSum s R (d + 1) =
      realizabilityParamSum s R d + realizabilityParamDesc s R d :=
  rfl

private lemma realizabilityParamSum_eq_sum_range (s : ℕ) (R : Finset ℕ) (d : ℕ) :
    realizabilityParamSum s R d = ∑ d' ∈ Finset.range d, realizabilityParamDesc s R d' := by
  induction d with
  | zero => simp [realizabilityParamSum]
  | succ d ih => rw [realizabilityParamSum_succ, ih, Finset.sum_range_succ]

private lemma realizabilityParamSum_eq_sum_Ioc (s : ℕ) (R : Finset ℕ) {i : ℕ} (hi : i ≤ s) :
    realizabilityParamSum s R (s - i) = ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t := by
  rw [realizabilityParamSum_eq_sum_range]
  refine Finset.sum_bij (fun d' _ ↦ s - d') ?_ ?_ ?_ ?_
  · intro d' hd'
    rw [Finset.mem_range] at hd'
    rw [Finset.mem_Ioc]
    omega
  · intro d₁ hd₁ d₂ hd₂ h
    rw [Finset.mem_range] at hd₁ hd₂
    omega
  · intro t ht
    rw [Finset.mem_Ioc] at ht
    exact ⟨s - t, Finset.mem_range.mpr (by omega), by omega⟩
  · intro d' hd'
    rw [Finset.mem_range] at hd'
    have hle : s - d' ≤ s := Nat.sub_le s d'
    rw [realizabilityParam, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      show s - (s - d') = d' by omega]

/-- Recurrence identity for `realizabilityParam` at `i ≤ s`. -/
theorem realizabilityParam_eq (s : ℕ) (R : Finset ℕ) {i : ℕ} (hi : i ≤ s) :
    realizabilityParam s R i =
      if i ∈ R.erase 0 then
        2 * ceilDiv
          (63 * s ^ 4 + (4 * s ^ 2 + s) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t)
          (4 * s + 1)
      else 0 := by
  rw [realizabilityParam, ite_eq_left_iff.mpr fun h ↦ absurd hi h, realizabilityParamDesc,
    show s - (s - i) = i by omega, realizabilityParamSum_eq_sum_Ioc s R hi]

/-- `realizabilityParam s R i = 0` when `s < i`. -/
theorem realizabilityParam_eq_zero_of_gt {s i : ℕ} (R : Finset ℕ) (hi : s < i) :
    realizabilityParam s R i = 0 := by
  rw [realizabilityParam, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- `realizabilityParam s R i = 0` when `i ∉ R.erase 0`. -/
theorem realizabilityParam_eq_zero_of_not_mem (s : ℕ) {R : Finset ℕ} {i : ℕ}
    (hi : i ∉ R.erase 0) : realizabilityParam s R i = 0 := by
  by_cases his : i ≤ s
  · rw [realizabilityParam_eq s R his, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  · exact realizabilityParam_eq_zero_of_gt R (by omega)

/-- Every `realizabilityParam s R i` is even. -/
theorem even_realizabilityParam (s : ℕ) (R : Finset ℕ) (i : ℕ) :
    2 ∣ realizabilityParam s R i := by
  by_cases his : i ≤ s
  · rw [realizabilityParam_eq s R his]
    split_ifs <;> simp
  · rw [realizabilityParam_eq_zero_of_gt R (by omega)]
    exact dvd_zero 2

/-- Half-parameter `m_i = x_i / 2` used as the cycle half-length in `multiAffixGrid`. -/
def halfParam (s : ℕ) (R : Finset ℕ) (i : ℕ) : ℕ :=
  realizabilityParam s R i / 2

/-- Definitional expansion of `halfParam`. -/
theorem halfParam_def :
    halfParam = fun (s : ℕ) (R : Finset ℕ) (i : ℕ) ↦ realizabilityParam s R i / 2 := by
  rfl

/-- Evaluation formula for `halfParam`. -/
@[simp]
theorem halfParam_apply (s : ℕ) (R : Finset ℕ) (i : ℕ) :
    halfParam s R i = realizabilityParam s R i / 2 := by
  rfl

/-- `2 * halfParam s R i = realizabilityParam s R i`. -/
theorem two_mul_halfParam (s : ℕ) (R : Finset ℕ) (i : ℕ) :
    2 * halfParam s R i = realizabilityParam s R i := by
  rw [halfParam_apply]
  exact Nat.mul_div_cancel' (even_realizabilityParam s R i)

/-- Explicit ceiling-division formula for `halfParam` when `i ≤ s` and `i ∈ R.erase 0`. -/
theorem halfParam_eq_of_mem {s : ℕ} {R : Finset ℕ} {i : ℕ} (hi : i ≤ s)
    (hiR : i ∈ R.erase 0) :
    halfParam s R i =
      ceilDiv (63 * s ^ 4 + (4 * s ^ 2 + s) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t)
        (4 * s + 1) := by
  rw [halfParam_apply, realizabilityParam_eq s R hi,
    ite_eq_left_iff.mpr fun h ↦ absurd hiR h, Nat.mul_div_cancel_left _ (by omega)]

/-- Lower bound on `(4 * s + 1) * halfParam s R i` for `i ∈ R.erase 0`, `i ≤ s`. -/
theorem le_mul_halfParam {s : ℕ} {R : Finset ℕ} {i : ℕ} (hi : i ≤ s) (hiR : i ∈ R.erase 0) :
    63 * s ^ 4 + (4 * s ^ 2 + s) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t ≤
      (4 * s + 1) * halfParam s R i := by
  rw [halfParam_eq_of_mem hi hiR]
  exact le_mul_ceilDiv _ (by omega)

/-- Lower bound on `(4 * s + 1) * realizabilityParam s R i` for `i ∈ R.erase 0`, `i ≤ s`. -/
theorem le_mul_realizabilityParam {s : ℕ} {R : Finset ℕ} {i : ℕ} (hi : i ≤ s)
    (hiR : i ∈ R.erase 0) :
    2 * (63 * s ^ 4 + (4 * s ^ 2 + s) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t) ≤
      (4 * s + 1) * realizabilityParam s R i := by
  have h := Nat.mul_le_mul_left 2 (le_mul_halfParam hi hiR)
  rwa [← Nat.mul_assoc, Nat.mul_comm 2 (4 * s + 1), Nat.mul_assoc, two_mul_halfParam] at h

/-- When `1 ≤ s`, `i ≤ s`, and `i ∈ R.erase 0`, the half-parameter satisfies `4 * s + 1 ≤ m_i`. -/
theorem four_mul_add_one_le_halfParam {s : ℕ} (hs : 1 ≤ s) {R : Finset ℕ} {i : ℕ} (hi : i ≤ s)
    (hiR : i ∈ R.erase 0) : 4 * s + 1 ≤ halfParam s R i := by
  have h1 : (4 * s + 1) * (4 * s + 1) ≤ 63 * s ^ 4 := by
    have hs2 : s ≤ s ^ 2 := by nlinarith
    have hs4 : s ^ 2 ≤ s ^ 4 := by nlinarith
    nlinarith
  have h2 : 63 * s ^ 4 ≤ (4 * s + 1) * halfParam s R i :=
    (Nat.le_add_right _ _).trans (le_mul_halfParam hi hiR)
  exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by omega)

/-- Inequality (4) of Theorem 2.7 for all `1 ≤ s`, `i ≤ s`, `i ∈ R.erase 0`:
`96 * s^4 + s * (4 * s + 1) * ∑_{t > i} x_t < (4 * s + 1) * x_i`. -/
theorem lt_mul_realizabilityParam_eq4 {s : ℕ} (hs : 1 ≤ s) {R : Finset ℕ} {i : ℕ} (hi : i ≤ s)
    (hiR : i ∈ R.erase 0) :
    96 * s ^ 4 + s * (4 * s + 1) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t <
      (4 * s + 1) * realizabilityParam s R i := by
  have hs4 : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s hs
  have h1 : 96 * s ^ 4 < 126 * s ^ 4 := by nlinarith
  have h2 : s * (4 * s + 1) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t ≤
      2 * (4 * s ^ 2 + s) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t := by
    have hcoeff : s * (4 * s + 1) ≤ 2 * (4 * s ^ 2 + s) := by nlinarith
    exact Nat.mul_le_mul_right _ hcoeff
  have h3 := le_mul_realizabilityParam hi hiR
  have hexp :
      2 * (63 * s ^ 4 + (4 * s ^ 2 + s) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t) =
        126 * s ^ 4 + 2 * (4 * s ^ 2 + s) * ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t := by
    ring
  omega

/-- Inequality (5) of Theorem 2.7 for all `1 ≤ s`, `i ≤ s`, `i ∈ R.erase 0`:
`63 * s^4 + 63 * s^3 < (4 * s + 1) * x_i`. -/
theorem lt_mul_realizabilityParam_eq5 {s : ℕ} (hs : 1 ≤ s) {R : Finset ℕ} {i : ℕ} (hi : i ≤ s)
    (hiR : i ∈ R.erase 0) :
    63 * s ^ 4 + 63 * s ^ 3 < (4 * s + 1) * realizabilityParam s R i := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hsum : 63 ≤ 63 * 1 ^ 4 + (4 * 1 ^ 2 + 1) *
        ∑ t ∈ Finset.Ioc i 1, realizabilityParam 1 R t := by omega
    have hceil : 13 ≤ halfParam 1 R i := by
      rw [halfParam_eq_of_mem hi hiR]
      exact le_trans (by decide : 13 ≤ ceilDiv 63 5) (ceilDiv_mono hsum)
    have hmul := two_mul_halfParam 1 R i
    omega
  · have hpow : s ^ 3 < s ^ 4 := by
      have hpos : 0 < s ^ 3 := Nat.pow_pos (by omega)
      nlinarith
    have hbase := le_mul_realizabilityParam hi hiR
    omega

end RealizabilityParameters

/-! ### 3. Base Graph `baseStarClique`, Affix Prefixes, and `realizabilityGraph` -/

section RealizabilityConstruction

/-- Base graph `G₀` on `Fin s ⊕ (Fin s × Fin (s + 1))` forming a clique `K_s` on `Sum.inl` with
`s + 1` pendant leaves attached to every clique vertex. -/
def baseStarClique (s : ℕ) : SimpleGraph (Fin s ⊕ (Fin s × Fin (s + 1))) where
  Adj u v := match u, v with
    | .inl x, .inl y => ¬ x = y
    | .inl x, .inr (y, _) => x = y
    | .inr (x, _), .inl y => x = y
    | .inr _, .inr _ => False
  symm := ⟨fun {u v} h ↦ by
    rcases u with x | ⟨x, _⟩ <;> rcases v with y | ⟨y, _⟩ <;> simp_all [eq_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | ⟨x, _⟩
    · exact h rfl
    · exact h⟩

@[simp]
theorem baseStarClique_adj_inl_inl (s : ℕ) (x y : Fin s) :
    (baseStarClique s).Adj (.inl x) (.inl y) ↔ ¬ x = y :=
  Iff.rfl

@[simp]
theorem baseStarClique_adj_inl_inr (s : ℕ) (x y : Fin s) (j : Fin (s + 1)) :
    (baseStarClique s).Adj (.inl x) (.inr (y, j)) ↔ x = y :=
  Iff.rfl

@[simp]
theorem baseStarClique_adj_inr_inl (s : ℕ) (x : Fin s) (j : Fin (s + 1)) (y : Fin s) :
    (baseStarClique s).Adj (.inr (x, j)) (.inl y) ↔ x = y :=
  Iff.rfl

@[simp]
theorem baseStarClique_adj_inr_inr (s : ℕ) (p q : Fin s × Fin (s + 1)) :
    ¬ (baseStarClique s).Adj (.inr p) (.inr q) :=
  id

/-- Vertex count of `baseStarClique s`: `s^2 + 2 * s`. -/
theorem card_baseStarClique_vertex (s : ℕ) :
    Fintype.card (Fin s ⊕ (Fin s × Fin (s + 1))) = s ^ 2 + 2 * s := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The nested affix prefix `A_a ⊆ K_s` consisting of the first `a` clique vertices. -/
def affixPrefix (s a : ℕ) : Finset (Fin s ⊕ (Fin s × Fin (s + 1))) :=
  (Finset.univ.filter fun u : Fin s ↦ u.1 < a).image Sum.inl

/-- Definitional expansion of `affixPrefix`. -/
theorem affixPrefix_def :
    affixPrefix = fun s a : ℕ ↦ (Finset.univ.filter fun u : Fin s ↦ u.1 < a).image Sum.inl := by
  rfl

/-- Membership characterization of `affixPrefix`. -/
@[simp]
theorem mem_affixPrefix (s a : ℕ) (v : Fin s ⊕ (Fin s × Fin (s + 1))) :
    v ∈ affixPrefix s a ↔ ∃ u : Fin s, u.1 < a ∧ v = Sum.inl u := by
  simp [affixPrefix, eq_comm]

/-- Monotonicity of `affixPrefix s a` in `a`. -/
theorem affixPrefix_mono (s : ℕ) {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    affixPrefix s a₁ ⊆ affixPrefix s a₂ := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := (mem_affixPrefix s a₁ v).mp hv
  exact (mem_affixPrefix s a₂ _).mpr ⟨u, hu.trans_le ha, rfl⟩

/-- Exact cardinality `(affixPrefix s a).card = a` whenever `a ≤ s`. -/
theorem card_affixPrefix {s a : ℕ} (ha : a ≤ s) : (affixPrefix s a).card = a := by
  rw [affixPrefix, Finset.card_image_of_injective _ Sum.inl_injective]
  let f : Fin a → Fin s := fun j ↦ ⟨j.1, j.2.trans_le ha⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (by simpa [f] using congrArg Fin.val h)
  have heq : (Finset.univ.filter fun u : Fin s ↦ u.1 < a) = Finset.univ.image f := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ a ≤ s`, `affixPrefix s a` is nonempty. -/
theorem affixPrefix_nonempty {s a : ℕ} (ha₁ : 1 ≤ a) (ha₂ : a ≤ s) :
    (affixPrefix s a).Nonempty := by
  have h0s : 0 < s := Nat.lt_of_lt_of_le Nat.zero_lt_one (ha₁.trans ha₂)
  exact ⟨Sum.inl ⟨0, h0s⟩, (mem_affixPrefix s a _).mpr ⟨⟨0, h0s⟩, ha₁, rfl⟩⟩

/-- Every clique vertex belonging to an affix family `A k₀` in `baseStarClique s` has `s + 1`
pendant leaf neighbors disjoint from all `A k`. -/
theorem baseStarClique_external_leaves {s : ℕ} {ι : Type*}
    (A : ι → Finset (Fin s ⊕ (Fin s × Fin (s + 1))))
    (hA : ∀ k a, a ∈ A k → ∃ u : Fin s, a = Sum.inl u) (k₀ : ι) :
    ∀ a ∈ A k₀, ∃ L : Finset (Fin s ⊕ (Fin s × Fin (s + 1))), s + 1 ≤ L.card ∧
      ∀ w ∈ L, (baseStarClique s).Adj a w ∧
        (∀ u, (baseStarClique s).Adj w u → u = a) ∧ ∀ k : ι, w ∉ A k := by
  intro a ha
  obtain ⟨u, rfl⟩ := hA k₀ a ha
  let f : Fin (s + 1) → Fin s ⊕ (Fin s × Fin (s + 1)) := fun j ↦ .inr (u, j)
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
    injection h with h1
    exact (Prod.ext_iff.mp h1).2
  refine ⟨Finset.univ.image f, ?_, fun w hw ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨by simp [f], fun v hv ↦ ?_, fun k hmem ↦ ?_⟩
    · rcases v with y | q
      · rw [baseStarClique_adj_inr_inl] at hv
        rw [hv]
      · exact absurd hv (baseStarClique_adj_inr_inr s (u, j) q)
    · obtain ⟨y, hy⟩ := hA k (.inr (u, j)) hmem
      cases hy

/-- Index type `R \ {0}` for the grid gadgets in `realizabilityGraph`. -/
abbrev RealizabilityIdx (R : Finset ℕ) : Type :=
  { j : ℕ // j ∈ R.erase 0 }

/-- Vertex type of `realizabilityGraph s R`. -/
abbrev RealizabilityVertex (s : ℕ) (R : Finset ℕ) : Type :=
  (Fin s ⊕ (Fin s × Fin (s + 1))) ⊕
    Σ k : RealizabilityIdx R,
      GadgetBody (affixPrefix s k.1).card (4 * s + 1) (halfParam s R k.1)

/-- Canonical bijection between `Fin (affixPrefix s k.1).card` and
`(affixPrefix s k.1 : Set _)`. -/
noncomputable def realizabilityAffixEquiv (s : ℕ) (R : Finset ℕ) (k : RealizabilityIdx R) :
    Fin (affixPrefix s k.1).card ≃
      (affixPrefix s k.1 : Set (Fin s ⊕ (Fin s × Fin (s + 1)))) :=
  (Finset.equivFin (affixPrefix s k.1)).symm

/-- The realizability graph `G(s, R)` built by affixing `⊞^{k}_{4s+1, x_k}` at `A_k` onto
`baseStarClique s` for every `k ∈ R \ {0}`. -/
noncomputable def realizabilityGraph (s : ℕ) (R : Finset ℕ) :
    SimpleGraph (RealizabilityVertex s R) :=
  multiAffixGrid (baseStarClique s) (fun k : RealizabilityIdx R ↦ affixPrefix s k.1)
    (realizabilityAffixEquiv s R) (fun _ ↦ 4 * s + 1) (fun k ↦ halfParam s R k.1)

/-- Definitional expansion of `realizabilityGraph`. -/
theorem realizabilityGraph_def (s : ℕ) (R : Finset ℕ) :
    realizabilityGraph s R =
      multiAffixGrid (baseStarClique s) (fun k : RealizabilityIdx R ↦ affixPrefix s k.1)
        (realizabilityAffixEquiv s R) (fun _ ↦ 4 * s + 1) (fun k ↦ halfParam s R k.1) := by
  rfl

end RealizabilityConstruction

/-! ### 4. Summation Identities and Vertex-Count Upper Bound (3) -/

section RealizabilityCard

/-- Rewriting a sum over `RealizabilityIdx R` as a sum over `R.erase 0`. -/
theorem sum_realizabilityIdx_eq {R : Finset ℕ} (f : ℕ → ℕ) :
    ∑ k : RealizabilityIdx R, f k.1 = ∑ j ∈ R.erase 0, f j :=
  Finset.sum_coe_sort (R.erase 0) f

private lemma sum_erase_zero_param_eq_sum_Icc {s : ℕ} {R : Finset ℕ}
    (hR : ∀ k ∈ R, k ≤ s) :
    ∑ j ∈ R.erase 0, realizabilityParam s R j =
      ∑ j ∈ Finset.Icc 1 s, realizabilityParam s R j := by
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hjR ↦ ?_)
  · rw [Finset.mem_erase] at hj
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj.1, hR j hj.2⟩
  · exact realizabilityParam_eq_zero_of_not_mem s hjR

/-- Extending a filtered sum over `(R.erase 0).filter (· ≤ i)` to `Finset.Icc 1 i`. -/
theorem sum_erase_zero_filter_le_eq_sum_Icc (s i : ℕ) (R : Finset ℕ) :
    ∑ j ∈ (R.erase 0).filter (· ≤ i), realizabilityParam s R j =
      ∑ j ∈ Finset.Icc 1 i, realizabilityParam s R j := by
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hjI hjF ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_erase] at hj
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj.1.1, hj.2⟩
  · rw [Finset.mem_Icc] at hjI
    rw [Finset.mem_filter, not_and] at hjF
    exact realizabilityParam_eq_zero_of_not_mem s (fun hmem ↦ (hjF hmem) hjI.2)

/-- Prefix sums of `realizabilityParam s R` are monotone in the upper endpoint. -/
theorem sum_Icc_realizabilityParam_mono (s : ℕ) (R : Finset ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t ≤
      ∑ t ∈ Finset.Icc 1 j, realizabilityParam s R t :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hij)

/-- Splitting the parameter sum over `Finset.Icc 1 s` at `i ≤ s`. -/
theorem sum_Icc_realizabilityParam_add_sum_Ioc (s : ℕ) (R : Finset ℕ) {i : ℕ}
    (hi : i ≤ s) :
    ∑ t ∈ Finset.Icc 1 i, realizabilityParam s R t +
        ∑ t ∈ Finset.Ioc i s, realizabilityParam s R t =
      ∑ t ∈ Finset.Icc 1 s, realizabilityParam s R t := by
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i s) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_Icc] at ht1
    rw [Finset.mem_Ioc] at ht2
    omega
  have hunion : Finset.Icc 1 i ∪ Finset.Ioc i s = Finset.Icc 1 s := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- The cardinality of `R.erase 0` is at most `s` when every element of `R` is at most `s`. -/
theorem card_erase_zero_le {s : ℕ} {R : Finset ℕ} (hR : ∀ k ∈ R, k ≤ s) :
    (R.erase 0).card ≤ s := by
  have hsub : R.erase 0 ⊆ Finset.Icc 1 s := fun j hj ↦ by
    rw [Finset.mem_erase] at hj
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj.1, hR j hj.2⟩
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

/-- Upper bound (3) on the vertex count of `realizabilityGraph s R` for `1 ≤ s`:
`|V(G)| ≤ 33 * s^3 + (4 * s + 1) * ∑_{t ∈ Icc 1 s} x_t`. -/
theorem card_realizabilityGraph_le {s : ℕ} (hs : 1 ≤ s) {R : Finset ℕ}
    (hR : ∀ k ∈ R, k ≤ s) :
    Fintype.card (RealizabilityVertex s R) ≤
      33 * s ^ 3 + (4 * s + 1) * ∑ t ∈ Finset.Icc 1 s, realizabilityParam s R t := by
  rw [card_multiAffixGrid (V := Fin s ⊕ (Fin s × Fin (s + 1)))
    (fun k : RealizabilityIdx R ↦ affixPrefix s k.1) (fun _ ↦ 4 * s + 1)
    (fun k ↦ halfParam s R k.1), card_baseStarClique_vertex]
  have hterm : ∀ k : RealizabilityIdx R,
      2 * (4 * s + 1) * ((affixPrefix s k.1).card + 2) +
          2 * halfParam s R k.1 * (4 * s + 1) =
        2 * (4 * s + 1) * (k.1 + 2) + (4 * s + 1) * realizabilityParam s R k.1 := by
    intro k
    have hk : k.1 ≤ s := hR k.1 (Finset.mem_of_mem_erase k.2)
    rw [card_affixPrefix hk]
    have hm := two_mul_halfParam s R k.1
    nlinarith
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_realizabilityIdx_eq fun t ↦ 2 * (4 * s + 1) * (t + 2),
    sum_realizabilityIdx_eq fun t ↦ (4 * s + 1) * realizabilityParam s R t]
  have hnonGrid :
      ∑ j ∈ R.erase 0, 2 * (4 * s + 1) * (j + 2) ≤ s * (2 * (4 * s + 1) * (s + 2)) := by
    calc ∑ j ∈ R.erase 0, 2 * (4 * s + 1) * (j + 2)
        ≤ ∑ _ ∈ R.erase 0, 2 * (4 * s + 1) * (s + 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact Nat.mul_le_mul_left _ (by have := hR j (Finset.mem_of_mem_erase hj); omega)
      _ = (R.erase 0).card * (2 * (4 * s + 1) * (s + 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s * (2 * (4 * s + 1) * (s + 2)) :=
          Nat.mul_le_mul_right _ (card_erase_zero_le hR)
  have hpoly : s ^ 2 + 2 * s + s * (2 * (4 * s + 1) * (s + 2)) ≤ 33 * s ^ 3 := by
    have hs2 : s ≤ s ^ 2 := by nlinarith
    have hs3 : s ^ 2 ≤ s ^ 3 := by nlinarith
    nlinarith
  have hgrid :
      ∑ j ∈ R.erase 0, (4 * s + 1) * realizabilityParam s R j =
        (4 * s + 1) * ∑ t ∈ Finset.Icc 1 s, realizabilityParam s R t := by
    rw [← Finset.mul_sum, sum_erase_zero_param_eq_sum_Icc hR]
  omega

end RealizabilityCard

end Papers.arxiv_2601_19775
