module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Troyanov, "The Isoperimetric Problem
   in Regular Trees", arXiv:2604.18769, https://arxiv.org/abs/2604.18769. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18769.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Isoperimetric Profile of the Regular Tree and Cheeger Constants

Section 3 formalization for Marc Troyanov, *The Isoperimetric Problem in Regular Trees*
(`arXiv:2604.18769`, `RegularTrees.tex`).

## Main declarations

- **Isoperimetric profile**: `innerIsoperimetricProfile`, `innerIsoperimetricProfile_le_self`,
  `exists_domain_ncard_eq_of_isTree`.
- **Lower bound and arithmetic lemmas**: `ncard_outerBoundary_le_mul_ncard_innerBoundary`,
  `innerBoundary_lower_bound_nat`, `innerBoundary_lower_bound_int`,
  `innerBoundary_lower_bound_real`, `ceil_profile_eq_self_iff`, `division_bounds`,
  `division_rem_pos_of_not_dvd`.
- **Optimal domain constructions and Figure 1**: `innerBoundary_eq_self_of_ncard_le`,
  `domain_union_outerBoundary`, `domain_sdiff_neighbors_of_degIn_one`, `figExampleD`.
- **Exact profile**: `innerIsoperimetricProfile_one`,
  `innerIsoperimetricProfile_eq_ceil`, `innerIsoperimetricProfile_eq_div`.
- **Cheeger constants**: `innerCheeger`, `outerCheeger`,
  `edgeCheeger`, `innerCheeger_eq_sInf_profile`, `innerCheeger_eq`, `outerCheeger_eq`,
  `edgeCheeger_eq`.

## Source correspondence

Corresponds to Section 3 (`\label{sec.mainthm}`, `RegularTrees.tex:381-675`):
- `I_d(k)` and `I_d(k) ≤ k` (`RegularTrees.tex:383-388`): `innerIsoperimetricProfile`,
  `innerIsoperimetricProfile_le_self`.
- `\label{lem:Id-lower}` (`RegularTrees.tex:406-419`):
  `ncard_outerBoundary_le_mul_ncard_innerBoundary`, `innerBoundary_lower_bound_int`,
  `innerBoundary_lower_bound_real`.
- `\label{lem:smallk}` (`RegularTrees.tex:422-435`): `ceil_profile_eq_self_iff`.
- `\label{lem:division}` (`RegularTrees.tex:440-464`): `division_bounds`,
  `division_rem_pos_of_not_dvd`.
- Cases (i)-(iii) and `\label{fig:example-D}` (`RegularTrees.tex:488-637`):
  `innerBoundary_eq_self_of_ncard_le`, `domain_union_outerBoundary`,
  `domain_sdiff_neighbors_of_degIn_one`, `figExampleD`.
- `\label{thm:Id}` / `\label{eq.isopofile}` (`RegularTrees.tex:390-396`):
  `innerIsoperimetricProfile_one`, `innerIsoperimetricProfile_eq_ceil`.
- `\label{subsec.cheeger}` (`RegularTrees.tex:639-675`): `innerCheeger`, `outerCheeger`,
  `edgeCheeger`, `innerCheeger_eq`, `outerCheeger_eq`, `edgeCheeger_eq`.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Inner Isoperimetric Profile and Domain Existence -/

section ProfileBasics

variable {V : Type*}

/-- The **inner vertex-isoperimetric profile** `I_G(k)` of a simple graph `G`: the minimum
cardinality of `G.innerBoundary D` over all domains `D` in `G` with `|D| = k` (taking value `0`
when no domain of cardinality `k` exists). -/
noncomputable def innerIsoperimetricProfile (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ D : Set V, IsDomain G D ∧ D.ncard = k ∧ (G.innerBoundary D).ncard = n}

/-- Definitional expansion of `innerIsoperimetricProfile`. -/
theorem innerIsoperimetricProfile_def (G : SimpleGraph V) (k : ℕ) :
    innerIsoperimetricProfile G k =
      sInf {n : ℕ | ∃ D : Set V, IsDomain G D ∧ D.ncard = k ∧ (G.innerBoundary D).ncard = n} := by
  rfl

/-- Every domain `D` witnesses `I_G(|D|) ≤ |∂D|`. -/
theorem innerIsoperimetricProfile_le {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    innerIsoperimetricProfile G D.ncard ≤ (G.innerBoundary D).ncard :=
  Nat.sInf_le ⟨D, hD, rfl, rfl⟩

/-- If a domain of cardinality `k` exists and every such domain satisfies `m ≤ |∂D|`, then
`m ≤ I_G(k)`. -/
theorem le_innerIsoperimetricProfile {G : SimpleGraph V} {k m : ℕ}
    (hex : ∃ D : Set V, IsDomain G D ∧ D.ncard = k)
    (hmin : ∀ D : Set V, IsDomain G D → D.ncard = k → m ≤ (G.innerBoundary D).ncard) :
    m ≤ innerIsoperimetricProfile G k := by
  rcases hex with ⟨D, hD, hcard⟩
  refine le_csInf ⟨(G.innerBoundary D).ncard, D, hD, hcard, rfl⟩ ?_
  rintro n ⟨D', hD', hcard', rfl⟩
  exact hmin D' hD' hcard'

/-- If a domain of size `k` exists, some domain `D` of size `k` attains `|∂D| = I_G(k)`. -/
theorem exists_domain_ncard_innerBoundary_eq_profile {G : SimpleGraph V} {k : ℕ}
    (hex : ∃ D : Set V, IsDomain G D ∧ D.ncard = k) :
    ∃ D : Set V, IsDomain G D ∧ D.ncard = k ∧
      (G.innerBoundary D).ncard = innerIsoperimetricProfile G k := by
  rcases hex with ⟨D₀, hD₀, hcard₀⟩
  let S : Set ℕ :=
    {n : ℕ | ∃ D : Set V, IsDomain G D ∧ D.ncard = k ∧ (G.innerBoundary D).ncard = n}
  have hmem : innerIsoperimetricProfile G k ∈ S :=
    Nat.sInf_mem (s := S) ⟨(G.innerBoundary D₀).ncard, D₀, hD₀, hcard₀, rfl⟩
  rcases hmem with ⟨D, hD, hcard, hbd⟩
  exact ⟨D, hD, hcard, hbd⟩

/-- When a domain of size `k` exists, `I_G(k) ≤ k` (`RegularTrees.tex:388`). -/
theorem innerIsoperimetricProfile_le_self {G : SimpleGraph V} {k : ℕ}
    (hex : ∃ D : Set V, IsDomain G D ∧ D.ncard = k) :
    innerIsoperimetricProfile G k ≤ k := by
  rcases hex with ⟨D, hD, hcard⟩
  rw [← hcard]
  exact (innerIsoperimetricProfile_le hD).trans hD.ncard_innerBoundary_le

private theorem degree_pathGraph_le_two (n : ℕ) (w : Fin n) :
    (pathGraph n).degree w ≤ 2 := by
  have hsub : Finset.image Fin.val ((pathGraph n).neighborFinset w) ⊆ {w.1 + 1, w.1 - 1} := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
    rw [mem_neighborFinset, pathGraph_adj] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hu with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by omega)
  have hle : ((pathGraph n).neighborFinset w).card ≤ ({w.1 + 1, w.1 - 1} : Finset ℕ).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    exact Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree] at hle
  exact hle.trans Finset.card_le_two

private theorem degree_pathGraph_endpoint {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  have heq : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext u
    have hu := u.isLt
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h ↦ by rcases h with h | h <;> omega, fun h ↦ Or.inr (by omega)⟩
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_singleton]

private theorem exists_pathGraph_domain_of_isTree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Set V, Nonempty (pathGraph k ≃g T.induce D) ∧ IsDomain T D ∧ D.ncard = k := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  obtain ⟨D, e, hD, _⟩ := exists_domain_iso_of_isTree (isTree_pathGraph.mpr (by omega))
    (fun w ↦ (degree_pathGraph_le_two k w).trans hd) hT hreg ⟨0, by omega⟩ v₀
  have hcard : D.ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv.symm, Nat.card_fin]
  exact ⟨D, ⟨e⟩, hD, hcard⟩

/-- Any locally finite `d`-regular tree (`2 ≤ d`) contains a domain of every cardinality
`k ≥ 1`. -/
theorem exists_domain_ncard_eq_of_isTree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Set V, IsDomain T D ∧ D.ncard = k := by
  obtain ⟨D, _, hD, hcard⟩ := exists_pathGraph_domain_of_isTree hT hreg hd hk
  exact ⟨D, hD, hcard⟩

end ProfileBasics

/-! ### 2. Lower Bound and Arithmetical Lemmas -/

section LowerBoundAndArithmetic

variable {V : Type*}

/-- **Key bound in `\label{lem:Id-lower}`**: for any domain `D` (`|D| ≥ 2`) in a locally finite
`d`-regular tree `T`, `|∂'D| ≤ (d - 1)|∂D|`. -/
theorem ncard_outerBoundary_le_mul_ncard_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    (T.outerBoundary D).ncard ≤ (d - 1) * (T.innerBoundary D).ncard := by
  rw [ncard_outerBoundary_eq_sum_innerBoundary hT hreg hD]
  have hle : ∑ x ∈ boundaryFinset T hD, (d - degIn T D x) ≤
      ∑ _x ∈ boundaryFinset T hD, (d - 1) := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hpos := degIn_pos_of_isDomain hD h2
      (T.innerBoundary_subset D ((mem_boundaryFinset T hD).mp hx))
    omega
  refine hle.trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, card_boundaryFinset, mul_comm]

/-- Natural-number form of `\label{lem:Id-lower}` (`RegularTrees.tex:406-411`). -/
theorem innerBoundary_lower_bound_nat {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    (d - 2) * D.ncard + 2 ≤ (d - 1) * (T.innerBoundary D).ncard := by
  rw [← ncard_outerBoundary_eq_of_isDomain hT hreg hd hD]
  exact ncard_outerBoundary_le_mul_ncard_innerBoundary hT hreg hD h2

/-- Integer form of `\label{lem:Id-lower}` (`RegularTrees.tex:406-411`). -/
theorem innerBoundary_lower_bound_int {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    ((d : ℤ) - 2) * D.ncard + 2 ≤ ((d : ℤ) - 1) * (T.innerBoundary D).ncard := by
  have hnat := innerBoundary_lower_bound_nat hT hreg hd hD h2
  zify [hd, show 1 ≤ d by omega] at hnat
  exact hnat

/-- Real lower bound `\label{lem:Id-lower}` (`RegularTrees.tex:406-411`): for `|D| ≥ 2` and
`d ≥ 2`, `((d - 2)|D| + 2) / (d - 1) ≤ |∂D|`. -/
theorem innerBoundary_lower_bound_real {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    (((d : ℝ) - 2) * D.ncard + 2) / ((d : ℝ) - 1) ≤ (T.innerBoundary D).ncard := by
  have hden : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [div_le_iff₀ hden]
  have hreal : (((((d : ℤ) - 2) * D.ncard + 2 : ℤ) : ℝ)) ≤
      (((((d : ℤ) - 1) * (T.innerBoundary D).ncard : ℤ) : ℝ)) := by
    exact_mod_cast innerBoundary_lower_bound_int hT hreg hd hD h2
  push_cast at hreal
  linarith

/-- Ceiling lower bound on `I_T(k)` for `2 ≤ d` and `2 ≤ k` (`RegularTrees.tex:475-482`). -/
theorem ceil_le_innerIsoperimetricProfile {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 2 ≤ k) :
    Nat.ceil ((((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)) ≤ innerIsoperimetricProfile T k := by
  refine le_innerIsoperimetricProfile
    (exists_domain_ncard_eq_of_isTree hT hreg hd (by omega)) fun D hD hcard ↦ ?_
  rw [Nat.ceil_le, ← hcard]
  exact innerBoundary_lower_bound_real hT hreg hd hD (by omega)

/-- **Lemma (`\label{lem:smallk}`, `RegularTrees.tex:422-427`)**: for `2 ≤ d` and `2 ≤ k`,
`k = ⌈((d - 2)k + 2) / (d - 1)⌉` if and only if `2 ≤ k ≤ d`. -/
theorem ceil_profile_eq_self_iff {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    k = Nat.ceil ((((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)) ↔ 2 ≤ k ∧ k ≤ d := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [eq_comm, Nat.ceil_eq_iff (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · rintro ⟨hlt, _⟩
    rw [lt_div_iff₀ hden] at hlt
    have hkd : (k : ℝ) < (d : ℝ) + 1 := by nlinarith
    exact ⟨hk, Nat.lt_succ_iff.mp (by exact_mod_cast hkd : k < d + 1)⟩
  · rintro ⟨_, hkd⟩
    have hkd_r : (k : ℝ) ≤ d := by exact_mod_cast hkd
    exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩

/-- **Lemma (`\label{lem:division}`, `RegularTrees.tex:440-446`)**: for `2 ≤ d` and `k ≥ d + 1`,
`s = ⌈(k - 2) / (d - 1)⌉` and `q = (d - 1)s - (k - 2)` satisfy `1 ≤ s`, `0 ≤ q < d - 1`, and
`k - 2 = (d - 1)s - q`. -/
theorem division_bounds {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k) :
    let s : ℕ := Nat.ceil (((k : ℝ) - 2) / ((d : ℝ) - 1))
    let q : ℤ := ((d : ℤ) - 1) * s - ((k : ℤ) - 2)
    1 ≤ s ∧ 0 ≤ q ∧ q < (d : ℤ) - 1 ∧ ((k : ℤ) - 2 = ((d : ℤ) - 1) * s - q) := by
  intro s q
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk_r : (d : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hs1 : 1 ≤ s := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_one]
    exact ((le_div_iff₀ hden).mpr (by linarith)).trans (Nat.le_ceil _)
  have hlt : ((s - 1 : ℕ) : ℝ) < ((k : ℝ) - 2) / ((d : ℝ) - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have := Nat.ceil_le.mpr hle
    omega
  rw [Nat.cast_sub hs1, Nat.cast_one, lt_div_iff₀ hden] at hlt
  have hle : ((k : ℝ) - 2) / ((d : ℝ) - 1) ≤ s := Nat.le_ceil _
  rw [div_le_iff₀ hden] at hle
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) ≤ (q : ℝ) := by dsimp [q]; push_cast; nlinarith
    exact_mod_cast this
  have hqd : q < (d : ℤ) - 1 := by
    have : (q : ℝ) < (d : ℝ) - 1 := by dsimp [q]; push_cast; nlinarith
    exact_mod_cast this
  exact ⟨hs1, hq0, hqd, by dsimp [q]; ring⟩

/-- Under `\label{lem:division}` (`3 ≤ d`, `d + 1 ≤ k`), when `k ≢ 2 [MOD d - 1]`, we have
`1 ≤ q` and `2 ≤ s`. -/
theorem division_rem_pos_of_not_dvd {d k : ℕ} (hd : 3 ≤ d) (hk : d + 1 ≤ k)
    (hdvd : ¬ (d - 1 ∣ k - 2)) :
    let s : ℕ := Nat.ceil (((k : ℝ) - 2) / ((d : ℝ) - 1))
    let q : ℤ := ((d : ℤ) - 1) * s - ((k : ℤ) - 2)
    1 ≤ q ∧ q < (d : ℤ) - 1 ∧ 2 ≤ s ∧ k = (d - 1) * s + 2 - q.toNat := by
  intro s q
  obtain ⟨hs1, hq0, hqd, hkeq⟩ := division_bounds (by omega) hk
  change 1 ≤ s at hs1
  change 0 ≤ q at hq0
  change q < (d : ℤ) - 1 at hqd
  change (k : ℤ) - 2 = ((d : ℤ) - 1) * s - q at hkeq
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hdvd
    refine ⟨s, ?_⟩
    zify [show 2 ≤ k by omega, show 1 ≤ d by omega]
    linarith
  have hq1 : 1 ≤ q := by omega
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs_eq : s = 1 := by omega
    have hk_z : (k : ℤ) = ((d : ℤ) - 1) * (1 : ℕ) + 2 - q := by
      rw [← hs_eq]; linarith
    omega
  have hq_cast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
  have hle_z : q ≤ ((d : ℤ) - 1) * s + 2 := by linarith
  have hle : q.toNat ≤ (d - 1) * s + 2 := by
    zify [show 1 ≤ d by omega]
    rwa [hq_cast]
  have hk_nat : k = (d - 1) * s + 2 - q.toNat := by
    zify [show 1 ≤ d by omega, hle]
    rw [hq_cast]
    linarith
  exact ⟨hq1, hqd, hs2, hk_nat⟩

end LowerBoundAndArithmetic

/-! ### 3. Optimal Domain Constructions (Cases (i)–(iii)) and Figure 1 -/

section Constructions

variable {V : Type*}

/-- **Case (i)** (`RegularTrees.tex:494-496`): in any locally finite `d`-regular graph, every
domain `D` with `|D| ≤ d` satisfies `∂D = D`. -/
theorem innerBoundary_eq_self_of_ncard_le {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {D : Set V} (hD : IsDomain G D)
    (hle : D.ncard ≤ d) : G.innerBoundary D = D := by
  refine Set.Subset.antisymm (G.innerBoundary_subset D) fun x hx ↦ ?_
  have hsub : G.neighborSet x ∩ D ⊆ D \ {x} := fun y ⟨hyN, hyD⟩ ↦
    ⟨hyD, fun h ↦ G.ne_of_adj hyN (Set.mem_singleton_iff.mp h).symm⟩
  have hdeg_le : degIn G D x ≤ (D \ {x}).ncard := by
    rw [degIn_def]
    exact Set.ncard_le_ncard hsub hD.finite.sdiff
  have hcard1 : (D \ {x}).ncard + 1 = D.ncard := Set.ncard_sdiff_singleton_add_one hx hD.finite
  exact (mem_innerBoundary_iff_degIn_lt G hx).mpr (by rw [hreg x]; omega)

private theorem connected_induce_union_outerBoundary_sdiff {T : SimpleGraph V}
    {A Q : Set V} (hA : IsDomain T A) (hQ : Q ⊆ T.outerBoundary A) :
    (T.induce ((A ∪ T.outerBoundary A) \ Q)).Connected := by
  let D : Set V := (A ∪ T.outerBoundary A) \ Q
  have hAD : A ⊆ D := fun a ha ↦
    ⟨Or.inl ha, fun haQ ↦ (Set.disjoint_left.mp (T.disjoint_outerBoundary A) ha) (hQ haQ)⟩
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  have _ : Nonempty D := ⟨⟨a₀, hAD ha₀⟩⟩
  refine Connected.mk fun u v ↦ ?_
  suffices hreach : ∀ w : D, (T.induce D).Reachable ⟨a₀, hAD ha₀⟩ w from
      (hreach u).symm.trans (hreach v)
  intro w
  have reach_A : ∀ {x : V} (hx : x ∈ A),
      (T.induce D).Reachable ⟨a₀, hAD ha₀⟩ ⟨x, hAD hx⟩ := fun {x} hx ↦ by
    obtain ⟨p⟩ := hA.connected ⟨a₀, ha₀⟩ ⟨x, hx⟩
    let f : T.induce A →g T.induce D := ⟨fun z ↦ ⟨z.1, hAD z.2⟩, fun h ↦ h⟩
    exact ⟨p.map f⟩
  rcases w.2.1 with hwA | ⟨_, y, hyA, hyw⟩
  · exact reach_A hwA
  · exact (reach_A hyA).trans (Adj.reachable (show (T.induce D).Adj ⟨y, hAD hyA⟩ w from hyw))

private theorem degIn_eq_one_of_mem_outerBoundary {T : SimpleGraph V} (hT : T.IsTree)
    {A D : Set V} (hA : IsDomain T A) (hAD : A ⊆ D) (hD_sub : D ⊆ A ∪ T.outerBoundary A)
    {y : V} (hy : y ∈ T.outerBoundary A) : degIn T D y = 1 := by
  obtain ⟨u, ⟨huA, hyu⟩, hu_uniq⟩ := outerBoundary_existsUnique_adj hT hA hy
  have heq : T.neighborSet y ∩ D = {u} := by
    ext z
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyz, hzD⟩ ↦ ?_, fun h ↦ h ▸ ⟨hyu, hAD huA⟩⟩
    rcases hD_sub hzD with hzA | hz_out
    · exact hu_uniq z ⟨hzA, hyz⟩
    · exact absurd hyz (isIndepSet_outerBoundary hT hA hy hz_out (T.ne_of_adj hyz))
  rw [degIn_def, heq, Set.ncard_singleton]

/-- **Case (ii) general construction** (`RegularTrees.tex:502-513`): for any domain `A` in a
locally finite `d`-regular tree (`2 ≤ d`), `D = A ∪ ∂'A` is a full domain with
`|D| = (d - 1)|A| + 2`, `∂D = ∂'A`, and `|∂D| = (d - 2)|A| + 2`. -/
theorem domain_union_outerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {A : Set V} (hA : IsDomain T A) :
    let D : Set V := A ∪ T.outerBoundary A
    IsDomain T D ∧ IsFullDomain T D ∧ D.ncard = (d - 1) * A.ncard + 2 ∧
      T.innerBoundary D = T.outerBoundary A ∧
      (T.innerBoundary D).ncard = (d - 2) * A.ncard + 2 := by
  intro D
  have hfin_out : (T.outerBoundary A).Finite := T.finite_outerBoundary_of_finite hA.finite
  have hD_conn : (T.induce D).Connected := by
    have h := connected_induce_union_outerBoundary_sdiff (Q := ∅) hA (Set.empty_subset _)
    rwa [Set.sdiff_empty] at h
  have hD : IsDomain T D := (isDomain_iff).mpr ⟨hA.finite.union hfin_out, hD_conn⟩
  have hcard_D : D.ncard = (d - 1) * A.ncard + 2 := by
    rw [Set.ncard_union_eq (T.disjoint_outerBoundary A) hA.finite hfin_out,
      ncard_outerBoundary_eq_of_isDomain hT hreg hd hA]
    have hd_eq : d - 1 = 1 + (d - 2) := by omega
    rw [hd_eq, add_mul, one_mul]
    ring
  have hbd : T.innerBoundary D = T.outerBoundary A := by
    ext z
    constructor
    · intro hz
      rcases (T.innerBoundary_subset D hz) with hzA | hz_out
      · exfalso
        rcases hz with ⟨_, w, hwD, hzw⟩
        exact hwD (Or.inr ⟨fun h ↦ hwD (Or.inl h), z, hzA, hzw⟩)
      · exact hz_out
    · intro hz
      have hdeg1 := degIn_eq_one_of_mem_outerBoundary hT hA Set.subset_union_left le_rfl hz
      exact (mem_innerBoundary_iff_degIn_lt T (Or.inr hz)).mpr (by rw [hdeg1, hreg z]; omega)
  have hfull : IsFullDomain T D := by
    refine (isFullDomain_iff).mpr
      ⟨hD, ?_, Set.Subset.antisymm ?_ (leafBoundary_subset_innerBoundary T D)⟩
    · have hApos := hA.ncard_pos; have hd1 : 1 ≤ d - 1 := by omega
      have hmul : 1 ≤ (d - 1) * A.ncard := Nat.mul_pos hd1 hApos
      omega
    · intro z hz
      have hz_out : z ∈ T.outerBoundary A := hbd ▸ hz
      exact (mem_leafBoundary_iff).mpr
        ⟨hz, degIn_eq_one_of_mem_outerBoundary hT hA Set.subset_union_left le_rfl hz_out⟩
  exact ⟨hD, hfull, hcard_D, hbd, by rw [hbd, ncard_outerBoundary_eq_of_isDomain hT hreg hd hA]⟩

/-- **Case (ii) existence** (`RegularTrees.tex:500-521`): for `3 ≤ d` and `1 ≤ s`, there exists
a full domain `D` with `|D| = (d - 1)s + 2` and `|∂D| = (d - 2)s + 2`. -/
theorem case_two_domain_exists {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 3 ≤ d)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ D : Set V, IsDomain T D ∧ IsFullDomain T D ∧ D.ncard = (d - 1) * s + 2 ∧
      (T.innerBoundary D).ncard = (d - 2) * s + 2 := by
  obtain ⟨A, hA, hcardA⟩ := exists_domain_ncard_eq_of_isTree hT hreg (by omega) hs
  obtain ⟨hD, hfull, hcardD, _, hcardB⟩ := domain_union_outerBoundary hT hreg (by omega) hA
  exact ⟨A ∪ T.outerBoundary A, hD, hfull, hcardA ▸ hcardD, hcardA ▸ hcardB⟩

/-- **Case (iii) general construction** (`RegularTrees.tex:530-544`): removing `q` (`1 ≤ q < d-1`)
external neighbors of a degree-`1` vertex `x ∈ A` from `A ∪ ∂'A` yields a domain `D` with
`|D| = (d - 1)|A| + 2 - q` and `|∂D| = (d - 2)|A| + 3 - q`. -/
theorem domain_sdiff_neighbors_of_degIn_one {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 3 ≤ d)
    {A : Set V} (hA : IsDomain T A) {x : V} (hxA : x ∈ A) (hxdeg : degIn T A x = 1)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < d - 1) :
    ∃ D : Set V, IsDomain T D ∧ D.ncard = (d - 1) * A.ncard + 2 - q ∧
      (T.innerBoundary D).ncard = (d - 2) * A.ncard + 3 - q := by
  classical
  let Next : Set V := T.neighborSet x ∩ T.outerBoundary A
  have hNext_fin : Next.Finite :=
    (T.finite_outerBoundary_of_finite hA.finite).subset Set.inter_subset_right
  have hNext_eq : Next = T.neighborSet x \ A := by
    ext w
    simp only [Next, Set.mem_inter_iff, mem_neighborSet, mem_outerBoundary_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hxw, hwA, _⟩ ↦ ⟨hxw, hwA⟩, fun ⟨hxw, hwA⟩ ↦ ⟨hxw, hwA, x, hxA, hxw⟩⟩
  have hNext_card : Next.ncard = d - 1 := by
    have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (T.neighborSet x) A
      (Set.toFinite (T.neighborSet x))
    rw [← degIn_def, ← hNext_eq] at hpart
    have hdeg : (T.neighborSet x).ncard = d := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hreg x]
    omega
  obtain ⟨Qfin, hQ_sub_fin, hQ_card⟩ :=
    Finset.exists_subset_card_eq (s := hNext_fin.toFinset) (n := q) (by
      rw [← Set.ncard_eq_toFinset_card _ hNext_fin, hNext_card]; omega)
  let Q : Set V := Qfin
  have hQ_fin : Q.Finite := Qfin.finite_toSet
  have hQ_sub_Next : Q ⊆ Next := fun w hw ↦ hNext_fin.mem_toFinset.mp (hQ_sub_fin hw)
  have hQ_sub_out : Q ⊆ T.outerBoundary A := hQ_sub_Next.trans Set.inter_subset_right
  have hQ_sub_U : Q ⊆ A ∪ T.outerBoundary A := hQ_sub_out.trans Set.subset_union_right
  have hQ_card' : Q.ncard = q := by rwa [Set.ncard_coe_finset]
  let D : Set V := (A ∪ T.outerBoundary A) \ Q
  have hfin_out : (T.outerBoundary A).Finite := T.finite_outerBoundary_of_finite hA.finite
  have hU_fin : (A ∪ T.outerBoundary A).Finite := hA.finite.union hfin_out
  have hD : IsDomain T D :=
    (isDomain_iff).mpr ⟨hU_fin.sdiff, connected_induce_union_outerBoundary_sdiff hA hQ_sub_out⟩
  have hAD : A ⊆ D := fun a ha ↦
    ⟨Or.inl ha, fun haQ ↦ (Set.disjoint_left.mp (T.disjoint_outerBoundary A) ha) (hQ_sub_out haQ)⟩
  have hD_eq : D = A ∪ (T.outerBoundary A \ Q) := by
    ext w
    simp only [D, Set.mem_sdiff, Set.mem_union]
    refine ⟨fun ⟨h, hwQ⟩ ↦ h.elim Or.inl (fun ho ↦ Or.inr ⟨ho, hwQ⟩), ?_⟩
    rintro (hwA | ⟨ho, hwQ⟩)
    · exact ⟨Or.inl hwA, fun h ↦
        (Set.disjoint_left.mp (T.disjoint_outerBoundary A) hwA) (hQ_sub_out h)⟩
    · exact ⟨Or.inr ho, hwQ⟩
  have hcard_D : D.ncard = (d - 1) * A.ncard + 2 - q := by
    rw [Set.ncard_sdiff hQ_sub_U hQ_fin,
      Set.ncard_union_eq (T.disjoint_outerBoundary A) hA.finite hfin_out,
      ncard_outerBoundary_eq_of_isDomain hT hreg (by omega) hA, hQ_card']
    have hd_eq : d - 1 = 1 + (d - 2) := by omega
    rw [hd_eq, add_mul, one_mul]
    ring_nf
  have hbd : T.innerBoundary D = insert x (T.outerBoundary A \ Q) := by
    ext z
    simp only [Set.mem_insert_iff]
    constructor
    · intro hz
      have hzD : z ∈ D := T.innerBoundary_subset D hz
      rw [hD_eq] at hzD
      rcases hzD with hzA | hz_out
      · by_cases hzx : z = x
        · exact Or.inl hzx
        · exfalso
          rcases hz with ⟨_, w, hwD, hzw⟩
          have hw_out : w ∈ T.outerBoundary A := ⟨fun hwA ↦ hwD (hAD hwA), z, hzA, hzw⟩
          have hwQ : w ∈ Q := by by_contra hw_nQ; exact hwD ⟨Or.inr hw_out, hw_nQ⟩
          have huniq := outerBoundary_existsUnique_adj hT hA hw_out
          exact hzx (huniq.unique ⟨hzA, hzw.symm⟩ ⟨hxA, (hQ_sub_Next hwQ).1.symm⟩)
      · exact Or.inr hz_out
    · rintro (hzx | ⟨hz_out, hzQ⟩)
      · obtain ⟨w, hwQ⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Q.ncard ≠ 0)
        exact ⟨hAD (hzx ▸ hxA), w, fun hwD ↦ hwD.2 hwQ, hzx ▸ (hQ_sub_Next hwQ).1⟩
      · have hdeg1 := degIn_eq_one_of_mem_outerBoundary hT hA hAD Set.sdiff_subset hz_out
        have hzD : z ∈ D := ⟨Or.inr hz_out, hzQ⟩
        exact (mem_innerBoundary_iff_degIn_lt T hzD).mpr
          (by rw [hdeg1, hreg z]; omega)
  have hx_nmem : x ∉ T.outerBoundary A \ Q := fun h ↦
    (Set.disjoint_left.mp (T.disjoint_outerBoundary A) hxA) h.1
  have hcard_bd : (T.innerBoundary D).ncard = (d - 2) * A.ncard + 3 - q := by
    rw [hbd, Set.ncard_insert_of_notMem hx_nmem hfin_out.sdiff,
      Set.ncard_sdiff hQ_sub_out hQ_fin, ncard_outerBoundary_eq_of_isDomain hT hreg (by omega) hA,
      hQ_card']
    have : d - 2 ≤ (d - 2) * A.ncard := Nat.le_mul_of_pos_right _ hA.ncard_pos
    omega
  exact ⟨D, hD, hcard_D, hcard_bd⟩

/-- **Case (iii) existence** (`RegularTrees.tex:525-545`): for `3 ≤ d`, `2 ≤ s`, and
`1 ≤ q < d - 1`, there exists a domain `D` with `|D| = (d - 1)s + 2 - q` and
`|∂D| = (d - 2)s + 3 - q`. -/
theorem case_three_domain_exists {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 3 ≤ d)
    {s q : ℕ} (hs : 2 ≤ s) (hq1 : 1 ≤ q) (hq2 : q < d - 1) :
    ∃ D : Set V, IsDomain T D ∧ D.ncard = (d - 1) * s + 2 - q ∧
      (T.innerBoundary D).ncard = (d - 2) * s + 3 - q := by
  obtain ⟨A, ⟨e⟩, hA, hcardA⟩ :=
    exists_pathGraph_domain_of_isTree hT hreg (by omega) (by omega : 1 ≤ s)
  let x_end : Fin s := ⟨s - 1, by omega⟩
  have hxdeg : degIn T A (e x_end).1 = 1 := by
    classical
    let eqv : (T.induce A).neighborSet (e x_end) ≃ (pathGraph s).neighborSet x_end :=
      { toFun := fun v ↦ ⟨e.symm v.1, by
          have hv := (e.symm.map_rel_iff).mpr v.2
          rwa [e.symm_apply_apply] at hv⟩
        invFun := fun u ↦ ⟨e u.1, e.map_rel_iff.mpr u.2⟩
        left_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
        right_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1) }
    let _ : Fintype ((T.induce A).neighborSet (e x_end)) := Fintype.ofEquiv _ eqv.symm
    rw [degIn_eq_induce_degree (e x_end).2, ← card_neighborSet_eq_degree,
      Fintype.card_congr eqv, card_neighborSet_eq_degree]
    exact degree_pathGraph_endpoint hs
  obtain ⟨D, hD, hcardD, hcardB⟩ :=
    domain_sdiff_neighbors_of_degIn_one hT hreg hd hA (e x_end).2 hxdeg hq1 hq2
  exact ⟨D, hD, hcardA ▸ hcardD, hcardA ▸ hcardB⟩

/-- **Figure 1 (`\label{fig:example-D}`, `RegularTrees.tex:567-637`)**: for `d = 4`, `s = 5`,
and `q = 2` in `regularTree 4`, there exists a domain `D` with `|D| = 15` and `|∂D| = 11`. -/
theorem figExampleD :
    ∃ D : Set (ReducedTreeWord 4), IsDomain (regularTree 4) D ∧ D.ncard = 15 ∧
      ((regularTree 4).innerBoundary D).ncard = 11 := by
  simpa using case_three_domain_exists (isTree_regularTree 4)
    (isRegularOfDegree_regularTree 4) (by omega) (s := 5) (q := 2) (by omega) (by omega) (by omega)

end Constructions

/-! ### 4. Main Theorem -/

section MainTheorem

variable {V : Type*}

private theorem ceil_nat_div_eq {a b : ℕ} (hb : 1 ≤ b) :
    Nat.ceil ((a : ℝ) / b) = (a + (b - 1)) / b := by
  by_cases ha : a = 0
  · subst ha
    simp only [Nat.cast_zero, zero_div, Nat.ceil_zero, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · set m : ℕ := (a + (b - 1)) / b
    have hm1 : 1 ≤ m := Nat.div_pos (by omega) hb
    have hle : m * b ≤ a + (b - 1) := Nat.div_mul_le_self (a + (b - 1)) b
    have hlt : a + (b - 1) < m * b + b := Nat.lt_div_mul_add (a := a + (b - 1)) hb
    have hsub_mul : (m - 1) * b + b = m * b := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_rhs => rw [hm_eq]
      rw [Nat.add_mul, one_mul]
    have hlo : (m - 1) * b < a := by omega
    have hhi : a ≤ m * b := by omega
    have hden : (0 : ℝ) < b := by exact_mod_cast hb
    rw [Nat.ceil_eq_iff (by omega : m ≠ 0), Nat.cast_sub hm1, Nat.cast_one,
      lt_div_iff₀ hden, div_le_iff₀ hden]
    refine ⟨?_, by exact_mod_cast hhi⟩
    have hlo_r : ((m - 1 : ℕ) : ℝ) * b < a := by exact_mod_cast hlo
    rwa [Nat.cast_sub hm1, Nat.cast_one] at hlo_r

/-- **`\label{thm:Id}` at `k = 1`**: for any locally finite `d`-regular tree (`2 ≤ d`),
`I_T(1) = 1`. -/
theorem innerIsoperimetricProfile_one {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) :
    innerIsoperimetricProfile T 1 = 1 := by
  have hex := exists_domain_ncard_eq_of_isTree hT hreg hd (k := 1) le_rfl
  exact le_antisymm (innerIsoperimetricProfile_le_self hex)
    (le_innerIsoperimetricProfile hex fun D hD _ ↦ hD.one_le_ncard_innerBoundary hT hreg hd)

/-- **Theorem (`\label{thm:Id}`, `RegularTrees.tex:390-396`)**: for any
locally finite `d`-regular tree (`2 ≤ d`) and `k ≥ 2`,
`I_T(k) = ⌈((d - 2)k + 2) / (d - 1)⌉`. -/
theorem innerIsoperimetricProfile_eq_ceil {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 2 ≤ k) :
    innerIsoperimetricProfile T k = Nat.ceil ((((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)) := by
  by_cases hd2 : d = 2
  · subst hd2
    have hex := exists_domain_ncard_eq_of_isTree hT hreg hd (by omega : 1 ≤ k)
    have hprof : innerIsoperimetricProfile T k = 2 := by
      refine le_antisymm ?_ (le_innerIsoperimetricProfile hex fun D hD hcard ↦
        two_le_ncard_innerBoundary hT hreg hd hD (by omega))
      rcases hex with ⟨D, hD, hcard⟩
      rw [← hcard]
      refine (innerIsoperimetricProfile_le hD).trans_eq ?_
      have hsum := ncard_outerBoundary_eq_sum_innerBoundary hT hreg hD
      rw [ncard_outerBoundary_eq_of_isDomain hT hreg hd hD] at hsum
      have hterm : ∑ x ∈ boundaryFinset T hD, (2 - degIn T D x) =
          ∑ _x ∈ boundaryFinset T hD, 1 := Finset.sum_congr rfl fun x hx ↦ by
        have hxB := (mem_boundaryFinset T hD).mp hx
        have := degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg hxB
        have := degIn_pos_of_isDomain hD (by omega) (T.innerBoundary_subset D hxB)
        omega
      rw [hterm, Finset.sum_const, smul_eq_mul, mul_one, card_boundaryFinset] at hsum
      omega
    have hval : ((((2 : ℕ) : ℝ) - 2) * k + 2) / (((2 : ℕ) : ℝ) - 1) = (2 : ℕ) := by norm_num
    rw [hprof, hval, Nat.ceil_natCast]
  · have hd3 : 3 ≤ d := by omega
    refine le_antisymm ?_ (ceil_le_innerIsoperimetricProfile hT hreg hd hk)
    by_cases hkd : k ≤ d
    · obtain ⟨D, hD, hcard⟩ := exists_domain_ncard_eq_of_isTree hT hreg hd (by omega : 1 ≤ k)
      have hbd := innerBoundary_eq_self_of_ncard_le hreg hD (hcard ▸ hkd)
      have hle : innerIsoperimetricProfile T k ≤ k := by
        simpa only [hcard, hbd] using innerIsoperimetricProfile_le hD
      rwa [← (ceil_profile_eq_self_iff hd hk).mpr ⟨hk, hkd⟩]
    · have hk_gt : d + 1 ≤ k := by omega
      have hden : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      by_cases hdvd : d - 1 ∣ k - 2
      · rcases hdvd with ⟨s, hs_eq⟩
        have hs1 : 1 ≤ s := by
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · simp at hs_eq; omega
          · exact hs_pos
        have hk_eq : k = (d - 1) * s + 2 := by omega
        obtain ⟨D, hD, _, hcardD, hcardB⟩ := case_two_domain_exists hT hreg hd3 hs1
        have hle := innerIsoperimetricProfile_le hD
        rw [hcardD, ← hk_eq, hcardB] at hle
        have hk_r : (k : ℝ) = ((d : ℝ) - 1) * s + 2 := by
          have := congrArg (Nat.cast (R := ℝ)) hk_eq
          push_cast [show 1 ≤ d by omega] at this
          exact this
        have hval : ((((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)) = (((d - 2) * s + 2 : ℕ) : ℝ) := by
          rw [hk_r]; push_cast [hd]; field_simp [hden.ne']; ring
        rw [hval, Nat.ceil_natCast]
        exact hle
      · obtain ⟨hq1, hqd, hs2, hk_eq⟩ := division_rem_pos_of_not_dvd hd3 hk_gt hdvd
        set s : ℕ := Nat.ceil (((k : ℝ) - 2) / ((d : ℝ) - 1))
        set q_int : ℤ := ((d : ℤ) - 1) * s - ((k : ℤ) - 2)
        set q : ℕ := q_int.toNat
        have hq_cast : (q : ℤ) = q_int := Int.toNat_of_nonneg (by linarith)
        have hq_lt : q < d - 1 := by zify [show 1 ≤ d by omega]; rw [hq_cast]; exact hqd
        have hq_ge : 1 ≤ q := by zify; rw [hq_cast]; exact hq1
        obtain ⟨D, hD, hcardD, hcardB⟩ := case_three_domain_exists hT hreg hd3 hs2 hq_ge hq_lt
        have hle := innerIsoperimetricProfile_le hD
        rw [hcardD, ← hk_eq, hcardB] at hle
        set m : ℕ := (d - 2) * s + 3 - q
        have h1 : d - 1 ≤ (d - 1) * s := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : d - 2 ≤ (d - 2) * s := Nat.le_mul_of_pos_right _ (by omega)
        have hm1 : 1 ≤ m := by omega
        have hm_r : (m : ℝ) = ((d : ℝ) - 2) * s + 3 - q := by
          have := Nat.cast_sub (R := ℝ) (by omega : q ≤ (d - 2) * s + 3)
          push_cast [hd] at this ⊢; exact this
        have hk_r : (k : ℝ) = ((d : ℝ) - 1) * s + 2 - q := by
          have := congrArg (Nat.cast (R := ℝ)) hk_eq
          rw [Nat.cast_sub (by omega : q ≤ (d - 1) * s + 2)] at this
          push_cast [show 1 ≤ d by omega] at this; exact this
        have hval : ((((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)) =
            (m : ℝ) - 1 + (q : ℝ) / ((d : ℝ) - 1) := by
          rw [hk_r, hm_r]; field_simp [hden.ne']; ring
        have hq_pos_r : (0 : ℝ) < q := by exact_mod_cast hq_ge
        have hq_lt_r : (q : ℝ) < (d : ℝ) - 1 := by
          have := (Nat.cast_lt (α := ℝ)).mpr hq_lt
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
        have hceil_eq : Nat.ceil ((((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)) = m := by
          rw [Nat.ceil_eq_iff (by omega : m ≠ 0), Nat.cast_sub hm1, Nat.cast_one, hval]
          have := div_pos hq_pos_r hden; have := (div_lt_one hden).mpr hq_lt_r
          constructor <;> linarith
        exact hle.trans_eq hceil_eq.symm

/-- Integer ceiling form of `\label{thm:Id}`: for `2 ≤ d` and `2 ≤ k`,
`I_T(k) = ((d - 2)k + 2 + (d - 2)) / (d - 1)`. -/
theorem innerIsoperimetricProfile_eq_div {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 2 ≤ k) :
    innerIsoperimetricProfile T k = ((d - 2) * k + 2 + (d - 2)) / (d - 1) := by
  rw [innerIsoperimetricProfile_eq_ceil hT hreg hd hk]
  have hcast : ((((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)) =
      (((d - 2) * k + 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) := by
    push_cast [hd, show 1 ≤ d by omega]; rfl
  rw [hcast, ceil_nat_div_eq (by omega : 1 ≤ d - 1), show (d - 1) - 1 = d - 2 by omega]

/-- **Figure 1 exact profile value**: `I_{T_4}(15) = 11`. -/
theorem innerIsoperimetricProfile_regularTree_four_fifteen :
    innerIsoperimetricProfile (regularTree 4) 15 = 11 := by
  rw [innerIsoperimetricProfile_eq_div (isTree_regularTree 4)
    (isRegularOfDegree_regularTree 4) (by omega) (by omega)]

end MainTheorem

/-! ### 5. Cheeger Constants -/

section CheegerConstants

variable {V : Type*}

/-- The **inner Cheeger constant** `h_in(G)` (`RegularTrees.tex:641-646`): the infimum of
`|∂D| / |D|` over all domains `D` in `G`. -/
noncomputable def innerCheeger (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ D : Set V, IsDomain G D ∧ r = ((G.innerBoundary D).ncard : ℝ) / D.ncard}

/-- Definitional expansion of `innerCheeger`. -/
theorem innerCheeger_def (G : SimpleGraph V) :
    innerCheeger G =
      sInf {r : ℝ | ∃ D : Set V, IsDomain G D ∧ r = ((G.innerBoundary D).ncard : ℝ) / D.ncard} := by
  rfl

/-- The **outer Cheeger constant** `h_out(G)` (`RegularTrees.tex:669`): the infimum of
`|∂'D| / |D|` over all domains `D` in `G`. -/
noncomputable def outerCheeger (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ D : Set V, IsDomain G D ∧ r = ((G.outerBoundary D).ncard : ℝ) / D.ncard}

/-- Definitional expansion of `outerCheeger`. -/
theorem outerCheeger_def (G : SimpleGraph V) :
    outerCheeger G =
      sInf {r : ℝ | ∃ D : Set V, IsDomain G D ∧ r = ((G.outerBoundary D).ncard : ℝ) / D.ncard} := by
  rfl

/-- The **edge Cheeger constant** (expansion constant) `h_edge(G)` (`RegularTrees.tex:669`): the
infimum of `|∂_edge D| / |D|` over all domains `D` in `G`. -/
noncomputable def edgeCheeger (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ D : Set V, IsDomain G D ∧ r = ((G.edgeBoundarySet D).ncard : ℝ) / D.ncard}

/-- Definitional expansion of `edgeCheeger`. -/
theorem edgeCheeger_def (G : SimpleGraph V) :
    edgeCheeger G =
      sInf {r : ℝ | ∃ D : Set V, IsDomain G D ∧
        r = ((G.edgeBoundarySet D).ncard : ℝ) / D.ncard} := by
  rfl

private theorem sInf_ratios_le {f : Set V → ℕ} {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) :
    sInf {r : ℝ | ∃ D' : Set V, IsDomain G D' ∧ r = (f D' : ℝ) / D'.ncard} ≤
      (f D : ℝ) / D.ncard :=
  csInf_le ⟨0, by rintro r ⟨D', _, rfl⟩; positivity⟩ ⟨D, hD, rfl⟩

private theorem le_sInf_ratios {f : Set V → ℕ} {G : SimpleGraph V}
    (hex : ∃ D : Set V, IsDomain G D) {c : ℝ}
    (hc : ∀ D : Set V, IsDomain G D → c ≤ (f D : ℝ) / D.ncard) :
    c ≤ sInf {r : ℝ | ∃ D : Set V, IsDomain G D ∧ r = (f D : ℝ) / D.ncard} := by
  rcases hex with ⟨D₀, hD₀⟩
  exact le_csInf ⟨_, D₀, hD₀, rfl⟩ fun r ⟨D, hD, hEq⟩ ↦ hEq ▸ hc D hD

/-- Every domain `D` bounds `innerCheeger G` from above by `|∂D| / |D|`. -/
theorem innerCheeger_le {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    innerCheeger G ≤ ((G.innerBoundary D).ncard : ℝ) / D.ncard :=
  sInf_ratios_le hD

/-- Lower bound criterion for `innerCheeger G` when at least one domain exists. -/
theorem le_innerCheeger {G : SimpleGraph V} (hex : ∃ D : Set V, IsDomain G D) {c : ℝ}
    (hc : ∀ D : Set V, IsDomain G D → c ≤ ((G.innerBoundary D).ncard : ℝ) / D.ncard) :
    c ≤ innerCheeger G :=
  le_sInf_ratios hex hc

/-- Every domain `D` bounds `outerCheeger G` from above by `|∂'D| / |D|`. -/
theorem outerCheeger_le {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    outerCheeger G ≤ ((G.outerBoundary D).ncard : ℝ) / D.ncard :=
  sInf_ratios_le hD

/-- Lower bound criterion for `outerCheeger G` when at least one domain exists. -/
theorem le_outerCheeger {G : SimpleGraph V} (hex : ∃ D : Set V, IsDomain G D) {c : ℝ}
    (hc : ∀ D : Set V, IsDomain G D → c ≤ ((G.outerBoundary D).ncard : ℝ) / D.ncard) :
    c ≤ outerCheeger G :=
  le_sInf_ratios hex hc

/-- Every domain `D` bounds `edgeCheeger G` from above by `|∂_edge D| / |D|`. -/
theorem edgeCheeger_le {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    edgeCheeger G ≤ ((G.edgeBoundarySet D).ncard : ℝ) / D.ncard :=
  sInf_ratios_le hD

/-- Lower bound criterion for `edgeCheeger G` when at least one domain exists. -/
theorem le_edgeCheeger {G : SimpleGraph V} (hex : ∃ D : Set V, IsDomain G D) {c : ℝ}
    (hc : ∀ D : Set V, IsDomain G D → c ≤ ((G.edgeBoundarySet D).ncard : ℝ) / D.ncard) :
    c ≤ edgeCheeger G :=
  le_sInf_ratios hex hc

/-- **Profile equivalence (`RegularTrees.tex:645`)**: when domains of every size `k ≥ 1` exist,
`h_in(G) = inf_{k ≥ 1} I_G(k) / k`. -/
theorem innerCheeger_eq_sInf_profile {G : SimpleGraph V}
    (hex : ∀ k : ℕ, 1 ≤ k → ∃ D : Set V, IsDomain G D ∧ D.ncard = k) :
    innerCheeger G =
      sInf {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = (innerIsoperimetricProfile G k : ℝ) / k} := by
  have hbdd : BddBelow {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = (innerIsoperimetricProfile G k : ℝ) / k} :=
    ⟨0, by rintro r ⟨k, _, rfl⟩; positivity⟩
  have hne : {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = (innerIsoperimetricProfile G k : ℝ) / k}.Nonempty :=
    ⟨_, 1, le_rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨k, hk, rfl⟩
    obtain ⟨D, hD, hcard, hbd⟩ := exists_domain_ncard_innerBoundary_eq_profile (hex k hk)
    simpa only [hcard, hbd] using innerCheeger_le hD
  · obtain ⟨D₀, hD₀, _⟩ := hex 1 le_rfl
    refine le_innerCheeger ⟨D₀, hD₀⟩ fun D hD ↦ ?_
    refine (csInf_le hbdd ⟨D.ncard, hD.ncard_pos, rfl⟩).trans ?_
    have hle_r : (innerIsoperimetricProfile G D.ncard : ℝ) ≤ (G.innerBoundary D).ncard := by
      exact_mod_cast innerIsoperimetricProfile_le hD
    exact div_le_div_of_nonneg_right hle_r (by positivity)

/-- Specialization of `innerCheeger_eq_sInf_profile` to a locally finite `d`-regular tree
(`2 ≤ d`). -/
theorem innerCheeger_eq_sInf_profile_of_isTree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) :
    innerCheeger T =
      sInf {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = (innerIsoperimetricProfile T k : ℝ) / k} :=
  innerCheeger_eq_sInf_profile fun _ hk ↦ exists_domain_ncard_eq_of_isTree hT hreg hd hk

/-- **Inner Cheeger constant of `T_d` (`RegularTrees.tex:649-664`)**: for `d ≥ 2`,
`h_in(T_d) = (d - 2) / (d - 1)`. -/
theorem innerCheeger_eq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) :
    innerCheeger T = ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨D₀, hD₀, _⟩ := exists_domain_ncard_eq_of_isTree hT hreg hd (k := 1) le_rfl
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨k', hk'⟩ := exists_nat_gt (3 / ε)
    set k : ℕ := max k' 2
    have hk2 : 2 ≤ k := le_max_right _ _
    have hk_gt : 3 / ε < k := hk'.trans_le (by exact_mod_cast le_max_left k' 2)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨D, hD, hcard, hbd⟩ := exists_domain_ncard_innerBoundary_eq_profile
      (exists_domain_ncard_eq_of_isTree hT hreg hd (by omega : 1 ≤ k))
    have hle_cheeger := innerCheeger_le hD
    rw [hcard, hbd, innerIsoperimetricProfile_eq_ceil hT hreg hd hk2] at hle_cheeger
    let x : ℝ := (((d : ℝ) - 2) * k + 2) / ((d : ℝ) - 1)
    have hdiv_lt : (Nat.ceil x : ℝ) / k < (x + 1) / k :=
      div_lt_div_of_pos_right (Nat.ceil_lt_add_one (by positivity)) hk_pos
    have h2_le : 2 / (((d : ℝ) - 1) * k) ≤ 2 / k := by
      gcongr
      calc (k : ℝ) = 1 * k := (one_mul _).symm
      _ ≤ ((d : ℝ) - 1) * k := by gcongr; linarith
    have hx_eq : (x + 1) / k =
        ((d : ℝ) - 2) / ((d : ℝ) - 1) + 2 / (((d : ℝ) - 1) * k) + 1 / k := by
      dsimp [x]; field_simp [hden.ne', hk_pos.ne']
    have h3_lt : 3 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_pos]; rw [div_lt_iff₀ hε] at hk_gt; linarith
    have h3_eq : (2 : ℝ) / k + 1 / k = 3 / k := by ring
    linarith
  · refine le_innerCheeger ⟨D₀, hD₀⟩ fun D hD ↦ ?_
    have hk_pos : (0 : ℝ) < D.ncard := by exact_mod_cast hD.ncard_pos
    by_cases h1 : D.ncard = 1
    · have hbd1 : (1 : ℝ) ≤ (T.innerBoundary D).ncard := by
        exact_mod_cast hD.one_le_ncard_innerBoundary hT hreg hd
      have hdiv : ((d : ℝ) - 2) / ((d : ℝ) - 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
      rw [h1, Nat.cast_one, div_one]
      exact hdiv.trans hbd1
    · have hlow := innerBoundary_lower_bound_real hT hreg hd hD (by have := hD.ncard_pos; omega)
      have h1 : ((d : ℝ) - 2) / ((d : ℝ) - 1) ≤
          ((((d : ℝ) - 2) * D.ncard + 2) / ((d : ℝ) - 1)) / D.ncard := by
        rw [le_div_iff₀ hk_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden]
        linarith
      exact h1.trans (div_le_div_of_nonneg_right hlow (by positivity))

/-- **Outer Cheeger constant of `T_d` (`RegularTrees.tex:669-672`)**: for `d ≥ 2`,
`h_out(T_d) = d - 2`. -/
theorem outerCheeger_eq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) :
    outerCheeger T = (d : ℝ) - 2 := by
  obtain ⟨D₀, hD₀, _⟩ := exists_domain_ncard_eq_of_isTree hT hreg hd (k := 1) le_rfl
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨k', hk'⟩ := exists_nat_gt (2 / ε)
    set k : ℕ := max k' 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hk_gt : 2 / ε < k := hk'.trans_le (by exact_mod_cast le_max_left k' 1)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    obtain ⟨D, hD, hcard⟩ := exists_domain_ncard_eq_of_isTree hT hreg hd hk1
    have hout_r : ((T.outerBoundary D).ncard : ℝ) = ((d : ℝ) - 2) * k + 2 := by
      have := congrArg (Nat.cast (R := ℝ)) (ncard_outerBoundary_eq_of_isDomain hT hreg hd hD)
      rw [hcard] at this; push_cast [hd] at this; exact this
    have hlt : 2 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_pos]; rw [div_lt_iff₀ hε] at hk_gt; linarith
    have hle := outerCheeger_le hD
    rw [hcard, hout_r] at hle
    have hdiv : (((d : ℝ) - 2) * k + 2) / k = ((d : ℝ) - 2) + 2 / k := by
      field_simp [hk_pos.ne']
    linarith
  · refine le_outerCheeger ⟨D₀, hD₀⟩ fun D hD ↦ ?_
    have hk_pos : (0 : ℝ) < D.ncard := by exact_mod_cast hD.ncard_pos
    have hout_r : ((T.outerBoundary D).ncard : ℝ) = ((d : ℝ) - 2) * D.ncard + 2 := by
      have := congrArg (Nat.cast (R := ℝ)) (ncard_outerBoundary_eq_of_isDomain hT hreg hd hD)
      push_cast [hd] at this; exact this
    rw [hout_r, le_div_iff₀ hk_pos]
    linarith

/-- In any tree, `edgeCheeger T = outerCheeger T`. -/
theorem edgeCheeger_eq_outerCheeger {T : SimpleGraph V} (hT : T.IsTree) :
    edgeCheeger T = outerCheeger T := by
  have heq : {r : ℝ | ∃ D : Set V, IsDomain T D ∧ r = ((T.edgeBoundarySet D).ncard : ℝ) / D.ncard} =
      {r : ℝ | ∃ D : Set V, IsDomain T D ∧ r = ((T.outerBoundary D).ncard : ℝ) / D.ncard} := by
    ext r
    constructor <;> rintro ⟨D, hD, rfl⟩ <;> refine ⟨D, hD, ?_⟩
    · rw [hT.ncard_edgeBoundarySet_eq_ncard_outerBoundary hD.connected]
    · rw [← hT.ncard_edgeBoundarySet_eq_ncard_outerBoundary hD.connected]
  rw [edgeCheeger_def, outerCheeger_def, heq]

/-- **Edge Cheeger constant of `T_d` (`RegularTrees.tex:669-672`)**: for `d ≥ 2`,
`h_edge(T_d) = d - 2`. -/
theorem edgeCheeger_eq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) :
    edgeCheeger T = (d : ℝ) - 2 :=
  (edgeCheeger_eq_outerCheeger hT).trans (outerCheeger_eq hT hreg hd)

end CheegerConstants

end Papers.arxiv_2604_18769
