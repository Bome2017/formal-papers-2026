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

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2604_18769.OptimalDomains

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Characterizations of Full Domains

Section 5 formalization for Marc Troyanov, *The Isoperimetric Problem in Regular Trees*
(`arXiv:2604.18769`, `RegularTrees.tex`), using standard Lean
axioms.

## Main declarations

- **Full-domain characterizations (Theorem 5.1)**: `isFullDomain_iff_ncard_innerBoundary_mul_eq`,
  `isFullDomain_iff_ncard_innerBoundary_eq_real`, `isFullDomain_iff_isOptimalDomain_and_modEq`,
  `IsFullDomain.connected_sdiff_innerBoundary`, `isFullDomain_iff_exists_union_outerBoundary`,
  `isFullDomain_iff_connected_interior_and_isIndepSet`, `fullDomain_tfae`.
- **Counterexample to literal Theorem 5.1 (f) → (a)**: `counterexample_thm5_1_f_implies_a`.
- **Edge cases and degree-2 remark (`RegularTrees.tex:965-969`)**:
  `sdiff_innerBoundary_eq_empty_of_ncard_eq_two`,
  `not_connected_sdiff_innerBoundary_of_ncard_eq_two`,
  `not_exists_union_outerBoundary_of_ncard_eq_two`, `isFullDomain_of_degree_two`.
- **Corollary 5.3 (`RegularTrees.tex:1054-1056`) and degree-2 singleton counterexample**:
  `isOptimalDomain_iff_isFullDomain_of_modEq`,
  `isOptimalDomain_iff_isFullDomain_of_three_le_degree`, `counterexample_cor5_3_d2_singleton`.

## Source correspondence

Corresponds to Section 5 (`RegularTrees.tex:943-1057`):
- Theorem 5.1 (`RegularTrees.tex:948-961`): `fullDomain_tfae` and individual equivalences
  `isFullDomain_iff_ncard_innerBoundary_eq_real`, `isFullDomain_iff_isOptimalDomain_and_modEq`,
  `isFullDomain_iff_connected_interior_and_isIndepSet`,
  `isFullDomain_iff_exists_union_outerBoundary`, plus the one-way implication
  `IsFullDomain.connected_sdiff_innerBoundary`.
- Remark 5.2 (`RegularTrees.tex:965-969`): `not_exists_union_outerBoundary_of_ncard_eq_two`,
  `sdiff_innerBoundary_eq_empty_of_ncard_eq_two`,
  `not_connected_sdiff_innerBoundary_of_ncard_eq_two`, `isFullDomain_of_degree_two`.
- Corollary 5.3 (`RegularTrees.tex:1054-1056`): `isOptimalDomain_iff_isFullDomain_of_modEq`,
  `isOptimalDomain_iff_isFullDomain_of_three_le_degree`.

## Formalization notes

Two local discrepancies in `arXiv:2604.18769v1` Section 5 (see `README.md#formalization-notes`):
1. In Theorem 5.1 (`RegularTrees.tex:957`), condition (f) ("`D \ ∂D` is connected") is
   strictly weaker than (a)–(e), (g): `counterexample_thm5_1_f_implies_a` exhibits a 5-vertex
   domain in `regularTree 3` whose interior `D \ ∂D` is a singleton (hence connected) while
   `D` is not full. The sharp equivalent repair is (f'): `(T.induce (D \ ∂D)).Connected ∧
   T.IsIndepSet (T.innerBoundary D)`.
2. In Corollary 5.3 (`RegularTrees.tex:1054-1056`), the congruence `|D| ≡ 2 [MOD d - 1]`
   allows `|D| = 1` when `d = 2` (since `d - 1 = 1`), where a singleton domain is optimal but
   not full (`counterexample_cor5_3_d2_singleton`). The sharp repairs add either `2 ≤ |D|`
   (`isOptimalDomain_iff_isFullDomain_of_modEq`) or `3 ≤ d`
   (`isOptimalDomain_iff_isFullDomain_of_three_le_degree`).
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Algebraic and Optimality Characterizations of Full Domains -/

section AlgebraicCharacterizations

variable {V : Type*}

/-- Natural-number form of Theorem 5.1 (a) ↔ (d): a domain `D` (`|D| ≥ 2`) in a locally finite
`d`-regular tree (`2 ≤ d`) is full if and only if `(d - 1) |∂D| = (d - 2) |D| + 2`. -/
theorem isFullDomain_iff_ncard_innerBoundary_mul_eq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    IsFullDomain T D ↔ (d - 1) * (T.innerBoundary D).ncard = (d - 2) * D.ncard + 2 := by
  rw [← tau_eq_zero_iff_isFullDomain hD h2]
  have hnat := tau_formula_nat hT hreg hd hD h2
  omega

/-- Theorem 5.1 (a) ↔ (d): a domain `D` (`|D| ≥ 2`) in a locally finite `d`-regular tree
(`2 ≤ d`) is full if and only if `|∂D| = ((d - 2)|D| + 2) / (d - 1)`. -/
theorem isFullDomain_iff_ncard_innerBoundary_eq_real {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    IsFullDomain T D ↔
      ((T.innerBoundary D).ncard : ℝ) = (((d : ℝ) - 2) * D.ncard + 2) / ((d : ℝ) - 1) := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [isFullDomain_iff_ncard_innerBoundary_mul_eq hT hreg hd hD h2, eq_div_iff hden.ne']
  have hcast :
      (((d - 1) * (T.innerBoundary D).ncard : ℕ) : ℝ) = (((d - 2) * D.ncard + 2 : ℕ) : ℝ) ↔
        (T.innerBoundary D).ncard * ((d : ℝ) - 1) = ((d : ℝ) - 2) * D.ncard + 2 := by
    push_cast [hd, show 1 ≤ d by omega]
    constructor <;> intro h <;> linarith
  rw [← hcast, Nat.cast_inj]

/-- Theorem 5.1 (a) ↔ (e): a domain `D` (`|D| ≥ 2`) in a locally finite `d`-regular tree
(`2 ≤ d`) is full if and only if `D` is optimal and `|D| ≡ 2 [MOD d - 1]`. -/
theorem isFullDomain_iff_isOptimalDomain_and_modEq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    IsFullDomain T D ↔ IsOptimalDomain T D ∧ D.ncard ≡ 2 [MOD d - 1] := by
  have hnat := tau_formula_nat hT hreg hd hD h2
  have hd1 : d - 1 = (d - 2) + 1 := by omega
  constructor
  · intro hF
    refine ⟨isOptimalDomain_of_isFullDomain hT hreg hd hF, ?_⟩
    have htau0 : tau T D = 0 := (tau_eq_zero_iff_isFullDomain hD h2).mpr hF
    have heq : (d - 1) * (T.innerBoundary D).ncard + D.ncard = (d - 1) * D.ncard + 2 := by
      have hmul : (d - 1) * (T.innerBoundary D).ncard = (d - 2) * D.ncard + 2 := by omega
      rw [hmul]
      calc
        (d - 2) * D.ncard + 2 + D.ncard = ((d - 2) + 1) * D.ncard + 2 := by ring
        _ = (d - 1) * D.ncard + 2 := by rw [← hd1]
    change D.ncard % (d - 1) = 2 % (d - 1)
    rw [← Nat.mul_add_mod (d - 1) (T.innerBoundary D).ncard D.ncard, heq, Nat.mul_add_mod]
  · rintro ⟨hopt, hmod⟩
    rw [← tau_eq_zero_iff_isFullDomain hD h2]
    have htau_le : tau T D ≤ d - 2 := (isOptimalDomain_iff_tau_le hT hreg hd hD h2).mp hopt
    have heq : (d - 1) * D.ncard + (tau T D + 2) =
        (d - 1) * (T.innerBoundary D).ncard + D.ncard := by
      have hmul : (d - 1) * D.ncard = (d - 2) * D.ncard + D.ncard := by
        rw [hd1, add_mul, one_mul]
      omega
    have hmod_tau : tau T D + 2 ≡ 0 + 2 [MOD d - 1] := by
      change (tau T D + 2) % (d - 1) = (0 + 2) % (d - 1)
      rw [zero_add, ← Nat.mul_add_mod (d - 1) D.ncard (tau T D + 2), heq, Nat.mul_add_mod]
      exact hmod
    have hmod0 : tau T D ≡ 0 [MOD d - 1] := Nat.ModEq.add_right_cancel' 2 hmod_tau
    change tau T D % (d - 1) = 0 % (d - 1) at hmod0
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : tau T D < d - 1)] at hmod0
    exact hmod0

end AlgebraicCharacterizations

/-! ### 2. Structural Characterizations and Theorem 5.1 (`fullDomain_tfae`) -/

section StructuralCharacterizations

variable {V : Type*}

private theorem walk_internal_two_le_degIn {G : SimpleGraph V} {D : Set V} (hD : D.Finite)
    {a b : D} (p : (G.induce D).Walk a b) (hp : p.IsPath)
    {w : D} (hw : w ∈ p.support) (hwa : w ≠ a) (hwb : w ≠ b) :
    2 ≤ degIn G D w.1 := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hwa
  | @cons a c b hadj q ih =>
    have hq : q.IsPath := hp.of_cons
    have ha_nmem : a ∉ q.support := (Walk.cons_isPath_iff hadj q).mp hp |>.2
    simp only [Walk.support_cons, List.mem_cons] at hw
    have hwq : w ∈ q.support := hw.resolve_left hwa
    by_cases hwc : w = c
    · subst hwc
      cases q with
      | nil => exact absurd rfl hwb
      | @cons _ e _ hadj' r =>
        have he_mem : e ∈ (Walk.cons hadj' r).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support r)
        have hae : a.1 ≠ e.1 := fun h ↦ ha_nmem (Subtype.ext h ▸ he_mem)
        have hsub : ({a.1, e.1} : Set V) ⊆ G.neighborSet w.1 ∩ D := by
          rintro z (rfl | rfl)
          · exact ⟨hadj.symm, a.2⟩
          · exact ⟨hadj', e.2⟩
        have hle := Set.ncard_le_ncard hsub (hD.inter_of_right _)
        rw [Set.ncard_pair hae] at hle
        rw [degIn_def]
        exact hle
    · exact ih hq hwq hwc hwb

private theorem eq_of_adj_of_degIn_eq_one {G : SimpleGraph V} {D : Set V} (hD : D.Finite)
    {x y z : V} (hy : y ∈ D) (hxy : G.Adj x y) (hdx : degIn G D x = 1)
    (hz : z ∈ D) (hxz : G.Adj x z) : z = y := by
  by_contra hzy
  have hsub : ({y, z} : Set V) ⊆ G.neighborSet x ∩ D := by
    rintro u (rfl | rfl)
    · exact ⟨hxy, hy⟩
    · exact ⟨hxz, hz⟩
  have hle := Set.ncard_le_ncard hsub (hD.inter_of_right _)
  rw [Set.ncard_pair (Ne.symm hzy)] at hle
  rw [degIn_def] at hdx
  omega

private theorem not_adj_of_degIn_eq_one_of_three_le {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) (h3 : 3 ≤ D.ncard) {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : G.Adj x y) (hdx : degIn G D x = 1) (hdy : degIn G D y = 1) : False := by
  have hsub : D ⊆ {x, y} := by
    intro z hz
    obtain ⟨p, hp⟩ := (hD.connected ⟨x, hx⟩ ⟨z, hz⟩).exists_isPath
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ h₁ q =>
      have hwy : w.1 = y := eq_of_adj_of_degIn_eq_one hD.finite hy hxy hdx w.2 h₁
      cases q with
      | nil => exact Or.inr hwy
      | @cons _ u _ h₂ r =>
        have hux : u.1 = x :=
          eq_of_adj_of_degIn_eq_one hD.finite hx hxy.symm hdy u.2 (hwy ▸ h₂)
        have hmem : (⟨x, hx⟩ : D) ∈ (Walk.cons h₂ r).support := by
          have : u = ⟨x, hx⟩ := Subtype.ext hux
          exact this ▸ List.mem_cons_of_mem _ (Walk.start_mem_support r)
        exact absurd hmem ((Walk.cons_isPath_iff h₁ _).mp hp).2
  have hle : D.ncard ≤ ({x, y} : Set V).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hpair : ({x, y} : Set V).ncard ≤ 2 := by
    calc
      ({x, y} : Set V).ncard ≤ ({y} : Set V).ncard + 1 := Set.ncard_insert_le x {y}
      _ = 2 := by rw [Set.ncard_singleton]
  omega

private theorem outerBoundary_sdiff_innerBoundary_subset (G : SimpleGraph V) (D : Set V) :
    G.outerBoundary (D \ G.innerBoundary D) ⊆ G.innerBoundary D := by
  rintro z ⟨hz_nint, y, ⟨hyD, hy_nbd⟩, hyz⟩
  have hzD : z ∈ D := by
    by_contra hz_nD
    exact hy_nbd ⟨hyD, z, hz_nD, hyz⟩
  by_contra hz_nbd
  exact hz_nint ⟨hzD, hz_nbd⟩

/-- **Theorem 5.1 (a) → (f)**: the interior `D \ ∂D` of a full domain `D` (`|D| ≥ 3`) in a
locally finite `d`-regular tree (`2 ≤ d`) induces a connected subgraph. -/
theorem IsFullDomain.connected_sdiff_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hF : IsFullDomain T D) (h3 : 3 ≤ D.ncard) :
    (T.induce (D \ T.innerBoundary D)).Connected := by
  have hD : IsDomain T D := hF.isDomain
  have h2 : 2 ≤ D.ncard := by omega
  have hne : (D \ T.innerBoundary D).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hbd_eq : T.innerBoundary D = D := Set.Subset.antisymm (T.innerBoundary_subset D) hemp
    have htau_hi := (tau_eq_ncard_sub_two_iff hT hreg hd hD h2).mpr hbd_eq
    have htau0 := (tau_eq_zero_iff_isFullDomain hD h2).mpr hF
    omega
  have _ : Nonempty ↥(D \ T.innerBoundary D) := Set.nonempty_coe_sort.mpr hne
  refine Connected.mk fun u v ↦ ?_
  obtain ⟨p, hp⟩ := (hD.connected ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩).exists_isPath
  have hsupp : ∀ w ∈ p.support, w.1 ∈ D \ T.innerBoundary D := fun w hw ↦ by
    by_cases hwu : w = ⟨u.1, u.2.1⟩
    · exact hwu ▸ u.2
    · by_cases hwv : w = ⟨v.1, v.2.1⟩
      · exact hwv ▸ v.2
      · refine ⟨w.2, fun hwB ↦ ?_⟩
        have hdeg2 := walk_internal_two_le_degIn hD.finite p hp hw hwu hwv
        have hleaf : w.1 ∈ leafBoundary T D := hF.innerBoundary_eq_leafBoundary ▸ hwB
        have hdeg1 := (mem_leafBoundary_iff.mp hleaf).2
        omega
  let emb : T.induce D →g T := (Embedding.induce D).toHom
  have hq_supp : ∀ z ∈ (p.map emb).support, z ∈ D \ T.innerBoundary D := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact hsupp w hw
  exact ⟨Walk.induce (D \ T.innerBoundary D) (p.map emb) hq_supp⟩

/-- **Theorem 5.1 (a) ↔ (g)**: a domain `D` (`|D| ≥ 3`) in a locally finite `d`-regular tree
(`2 ≤ d`) is full if and only if `D = D₁ ∪ ∂'D₁` for some subdomain `D₁ ⊆ D`. -/
theorem isFullDomain_iff_exists_union_outerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h3 : 3 ≤ D.ncard) :
    IsFullDomain T D ↔ ∃ D₁ : Set V, IsDomain T D₁ ∧ D₁ ⊆ D ∧ D = D₁ ∪ T.outerBoundary D₁ := by
  constructor
  · intro hF
    let D₀ : Set V := D \ T.innerBoundary D
    have hD₀ : IsDomain T D₀ :=
      isDomain_iff.mpr ⟨hD.finite.sdiff, hF.connected_sdiff_innerBoundary hT hreg hd h3⟩
    have hout_eq : T.outerBoundary D₀ = T.innerBoundary D := by
      refine Set.Subset.antisymm (outerBoundary_sdiff_innerBoundary_subset T D) fun x hxB ↦ ?_
      refine ⟨fun h ↦ h.2 hxB, ?_⟩
      have hdeg1 : degIn T D x = 1 :=
        (mem_leafBoundary_iff.mp (hF.innerBoundary_eq_leafBoundary ▸ hxB)).2
      have hne_nb : (T.neighborSet x ∩ D).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [← degIn_def]; omega)
      obtain ⟨y, hxy, hyD⟩ := hne_nb
      refine ⟨y, ⟨hyD, fun hyB ↦ ?_⟩, hxy.symm⟩
      have hy_deg1 : degIn T D y = 1 :=
        (mem_leafBoundary_iff.mp (hF.innerBoundary_eq_leafBoundary ▸ hyB)).2
      exact not_adj_of_degIn_eq_one_of_three_le hD h3 hxB.1 hyD hxy hdeg1 hy_deg1
    refine ⟨D₀, hD₀, Set.sdiff_subset, ?_⟩
    rw [hout_eq, Set.sdiff_union_of_subset (T.innerBoundary_subset D)]
  · rintro ⟨D₁, hD₁, _, rfl⟩
    exact (domain_union_outerBoundary hT hreg hd hD₁).2.1

/-- **Theorem 5.1 (a) ↔ (f') (sharp repair of condition (f))**: a domain `D` (`|D| ≥ 3`) in a
locally finite `d`-regular tree (`2 ≤ d`) is full if and only if `D \ ∂D` induces a connected
subgraph and `∂D` is an independent set in `T`. -/
theorem isFullDomain_iff_connected_interior_and_isIndepSet {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h3 : 3 ≤ D.ncard) :
    IsFullDomain T D ↔
      (T.induce (D \ T.innerBoundary D)).Connected ∧ T.IsIndepSet (T.innerBoundary D) := by
  constructor
  · intro hF
    obtain ⟨D₁, hD₁, _, rfl⟩ :=
      (isFullDomain_iff_exists_union_outerBoundary hT hreg hd hD h3).mp hF
    obtain ⟨_, _, _, hbd, _⟩ := domain_union_outerBoundary hT hreg hd hD₁
    have hsdiff : (D₁ ∪ T.outerBoundary D₁) \ T.innerBoundary (D₁ ∪ T.outerBoundary D₁) = D₁ := by
      rw [hbd, Set.union_sdiff_right, (T.disjoint_outerBoundary D₁).sdiff_eq_left]
    refine ⟨?_, ?_⟩
    · rw [hsdiff]
      exact hD₁.connected
    · rw [hbd]
      exact isIndepSet_outerBoundary hT hD₁
  · rintro ⟨hconn, hindep⟩
    rw [isFullDomain_iff_exists_union_outerBoundary hT hreg hd hD h3]
    let D₀ : Set V := D \ T.innerBoundary D
    have hD₀ : IsDomain T D₀ := isDomain_iff.mpr ⟨hD.finite.sdiff, hconn⟩
    have hout_eq : T.outerBoundary D₀ = T.innerBoundary D := by
      refine Set.Subset.antisymm (outerBoundary_sdiff_innerBoundary_subset T D) fun x hxB ↦ ?_
      refine ⟨fun h ↦ h.2 hxB, ?_⟩
      have hpos : 1 ≤ degIn T D x := degIn_pos_of_isDomain hD (by omega) hxB.1
      have hne_nb : (T.neighborSet x ∩ D).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [← degIn_def]; omega)
      obtain ⟨y, hxy, hyD⟩ := hne_nb
      refine ⟨y, ⟨hyD, fun hyB ↦ hindep hxB hyB (T.ne_of_adj hxy) hxy⟩, hxy.symm⟩
    refine ⟨D₀, hD₀, Set.sdiff_subset, ?_⟩
    rw [hout_eq, Set.sdiff_union_of_subset (T.innerBoundary_subset D)]

/-- **Theorem 5.1 (`fullDomain_tfae`)**: for any domain `D` with `|D| ≥ 3` in a locally finite
`d`-regular tree (`2 ≤ d`), conditions (a), (b), (c), (d), (e), repaired (f'), and (g) are
equivalent. -/
theorem fullDomain_tfae {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h3 : 3 ≤ D.ncard) :
    List.TFAE
      [ IsFullDomain T D,
        residualBoundary T D = ∅,
        tau T D = 0,
        ((T.innerBoundary D).ncard : ℝ) = (((d : ℝ) - 2) * D.ncard + 2) / ((d : ℝ) - 1),
        IsOptimalDomain T D ∧ D.ncard ≡ 2 [MOD d - 1],
        (T.induce (D \ T.innerBoundary D)).Connected ∧ T.IsIndepSet (T.innerBoundary D),
        ∃ D₁ : Set V, IsDomain T D₁ ∧ D₁ ⊆ D ∧ D = D₁ ∪ T.outerBoundary D₁ ] := by
  have h2 : 2 ≤ D.ncard := by omega
  tfae_have 1 ↔ 2 := by
    rw [isFullDomain_iff_residualBoundary_empty]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hD, h2, h⟩⟩
  tfae_have 1 ↔ 3 := (tau_eq_zero_iff_isFullDomain hD h2).symm
  tfae_have 1 ↔ 4 := isFullDomain_iff_ncard_innerBoundary_eq_real hT hreg hd hD h2
  tfae_have 1 ↔ 5 := isFullDomain_iff_isOptimalDomain_and_modEq hT hreg hd hD h2
  tfae_have 1 ↔ 6 := isFullDomain_iff_connected_interior_and_isIndepSet hT hreg hd hD h3
  tfae_have 1 ↔ 7 := isFullDomain_iff_exists_union_outerBoundary hT hreg hd hD h3
  tfae_finish

end StructuralCharacterizations

/-! ### 3. Counterexample to Literal Theorem 5.1 (f) → (a) -/

section CounterexampleThm51

private def ceRoot : ReducedTreeWord 3 := reducedTreeRoot 3
private def ceA0 : ReducedTreeWord 3 := ⟨[(0 : Fin 3)], List.isChain_singleton _⟩
private def ceA1 : ReducedTreeWord 3 := ⟨[(1 : Fin 3)], List.isChain_singleton _⟩
private def ceA2 : ReducedTreeWord 3 := ⟨[(2 : Fin 3)], List.isChain_singleton _⟩
private def ceB : ReducedTreeWord 3 :=
  ⟨[(0 : Fin 3), (1 : Fin 3)], List.isChain_pair.mpr (by decide)⟩
private def ceOutA0 : ReducedTreeWord 3 :=
  ⟨[(1 : Fin 3), (0 : Fin 3)], List.isChain_pair.mpr (by decide)⟩
private def ceOutA1 : ReducedTreeWord 3 :=
  ⟨[(2 : Fin 3), (1 : Fin 3)], List.isChain_pair.mpr (by decide)⟩
private def ceOutA2 : ReducedTreeWord 3 :=
  ⟨[(0 : Fin 3), (2 : Fin 3)], List.isChain_pair.mpr (by decide)⟩
private def ceOutB : ReducedTreeWord 3 :=
  ⟨[(1 : Fin 3), (0 : Fin 3), (1 : Fin 3)], by simp⟩

private def ceDomain : Set (ReducedTreeWord 3) := {ceRoot, ceA0, ceA1, ceA2, ceB}

private theorem ceWord_ne {u v : ReducedTreeWord 3} (h : u.word ≠ v.word) : u ≠ v :=
  fun heq ↦ h (congrArg ReducedTreeWord.word heq)

private theorem ce_adj_root_a0 : (regularTree 3).Adj ceRoot ceA0 :=
  (regularTree_adj 3 _ _).mpr (Or.inl ⟨0, rfl⟩)

private theorem ce_adj_root_a1 : (regularTree 3).Adj ceRoot ceA1 :=
  (regularTree_adj 3 _ _).mpr (Or.inl ⟨1, rfl⟩)

private theorem ce_adj_root_a2 : (regularTree 3).Adj ceRoot ceA2 :=
  (regularTree_adj 3 _ _).mpr (Or.inl ⟨2, rfl⟩)

private theorem ce_adj_a1_b : (regularTree 3).Adj ceA1 ceB :=
  (regularTree_adj 3 _ _).mpr (Or.inl ⟨0, rfl⟩)

/-- **Counterexample to literal Theorem 5.1 (f) → (a)**: in `regularTree 3`, the 5-vertex domain
`D = {[], [0], [1], [2], [0, 1]}` satisfies `|D| = 5 ≥ 3` and has connected interior
`D \ ∂D = {[]}`, yet `[1] ∈ R(D)` so `D` is not full. -/
theorem counterexample_thm5_1_f_implies_a :
    ∃ D : Set (ReducedTreeWord 3),
      IsDomain (regularTree 3) D ∧ D.ncard = 5 ∧ 3 ≤ D.ncard ∧
      ((regularTree 3).induce (D \ (regularTree 3).innerBoundary D)).Connected ∧
      ¬ IsFullDomain (regularTree 3) D := by
  have hfinD : ceDomain.Finite := by
    change ({ceRoot, ceA0, ceA1, ceA2, ceB} : Set (ReducedTreeWord 3)).Finite
    exact Set.toFinite _
  have hcard : ceDomain.ncard = 5 := by
    have h1 : ceRoot ∉ ({ceA0, ceA1, ceA2, ceB} : Set (ReducedTreeWord 3)) := by
      rintro (h | h | h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
    have h2 : ceA0 ∉ ({ceA1, ceA2, ceB} : Set (ReducedTreeWord 3)) := by
      rintro (h | h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
    have h3 : ceA1 ∉ ({ceA2, ceB} : Set (ReducedTreeWord 3)) := by
      rintro (h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
    have h4 : ceA2 ≠ ceB := ceWord_ne (by decide)
    change ({ceRoot, ceA0, ceA1, ceA2, ceB} : Set (ReducedTreeWord 3)).ncard = 5
    rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
      Set.ncard_insert_of_notMem h2 (Set.toFinite _),
      Set.ncard_insert_of_notMem h3 (Set.toFinite _),
      Set.ncard_pair h4]
  refine ⟨ceDomain, ?_, hcard, by omega, ?_, ?_⟩
  · refine isDomain_iff.mpr ⟨hfinD, ?_⟩
    have _ : Nonempty ceDomain := ⟨⟨ceRoot, Or.inl rfl⟩⟩
    refine Connected.mk fun u v ↦ ?_
    suffices h : ∀ w : ceDomain,
        ((regularTree 3).induce ceDomain).Reachable ⟨ceRoot, Or.inl rfl⟩ w from
        (h u).symm.trans (h v)
    rintro ⟨w, rfl | rfl | rfl | rfl | rfl⟩
    · exact Reachable.refl _
    · exact Adj.reachable ce_adj_root_a0
    · exact Adj.reachable ce_adj_root_a1
    · exact Adj.reachable ce_adj_root_a2
    · have h01 : ((regularTree 3).induce ceDomain).Adj
          ⟨ceRoot, Or.inl rfl⟩ ⟨ceA1, Or.inr (Or.inr (Or.inl rfl))⟩ := ce_adj_root_a1
      have h1b : ((regularTree 3).induce ceDomain).Adj
          ⟨ceA1, Or.inr (Or.inr (Or.inl rfl))⟩
          ⟨ceB, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ := ce_adj_a1_b
      exact (Adj.reachable h01).trans (Adj.reachable h1b)
  · have hint : ceDomain \ (regularTree 3).innerBoundary ceDomain = {ceRoot} := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hwD, hw_nbd⟩
        rcases hwD with rfl | rfl | rfl | rfl | rfl
        · rfl
        · exfalso; apply hw_nbd
          refine ⟨Or.inr (Or.inl rfl), ceOutA0, ?_, (regularTree_adj 3 _ _).mpr (Or.inl ⟨1, rfl⟩)⟩
          rintro (h | h | h | h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
        · exfalso; apply hw_nbd
          refine ⟨Or.inr (Or.inr (Or.inl rfl)), ceOutA1, ?_,
            (regularTree_adj 3 _ _).mpr (Or.inl ⟨2, rfl⟩)⟩
          rintro (h | h | h | h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
        · exfalso; apply hw_nbd
          refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ceOutA2, ?_,
            (regularTree_adj 3 _ _).mpr (Or.inl ⟨0, rfl⟩)⟩
          rintro (h | h | h | h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
        · exfalso; apply hw_nbd
          refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ceOutB, ?_,
            (regularTree_adj 3 _ _).mpr (Or.inl ⟨1, rfl⟩)⟩
          rintro (h | h | h | h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
      · rintro rfl
        refine ⟨Or.inl rfl, fun ⟨_, z, hz_nD, hadj⟩ ↦ ?_⟩
        rcases (regularTree_adj 3 ceRoot z).mp hadj with ⟨a, ha⟩ | ⟨a, ha⟩
        · fin_cases a
          · exact hz_nD (Or.inr (Or.inl (ReducedTreeWord.ext ha)))
          · exact hz_nD (Or.inr (Or.inr (Or.inl (ReducedTreeWord.ext ha))))
          · exact hz_nD (Or.inr (Or.inr (Or.inr (Or.inl (ReducedTreeWord.ext ha)))))
        · rw [ceRoot, word_reducedTreeRoot] at ha
          simp at ha
    rw [hint]
    have _ : Nonempty ({ceRoot} : Set (ReducedTreeWord 3)) := ⟨⟨ceRoot, rfl⟩⟩
    refine Connected.mk fun u v ↦ ?_
    have huv : u = v := Subtype.ext (by rcases u with ⟨_, rfl⟩; rcases v with ⟨_, rfl⟩; rfl)
    exact huv ▸ Reachable.refl u
  · intro hF
    have ha1_bd : ceA1 ∈ (regularTree 3).innerBoundary ceDomain := by
      refine ⟨Or.inr (Or.inr (Or.inl rfl)), ceOutA1, ?_,
        (regularTree_adj 3 _ _).mpr (Or.inl ⟨2, rfl⟩)⟩
      rintro (h | h | h | h | h) <;> exact absurd (congrArg ReducedTreeWord.word h) (by decide)
    have ha1_deg : 2 ≤ degIn (regularTree 3) ceDomain ceA1 := by
      have hsub : ({ceRoot, ceB} : Set (ReducedTreeWord 3)) ⊆
          (regularTree 3).neighborSet ceA1 ∩ ceDomain := by
        rintro z (rfl | rfl)
        · exact ⟨ce_adj_root_a1.symm, Or.inl rfl⟩
        · exact ⟨ce_adj_a1_b, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      have hle := Set.ncard_le_ncard hsub (hfinD.inter_of_right _)
      rw [Set.ncard_pair (ceWord_ne (by decide))] at hle
      rw [degIn_def]
      exact hle
    have ha1_R : ceA1 ∈ residualBoundary (regularTree 3) ceDomain :=
      mem_residualBoundary_iff.mpr ⟨ha1_bd, ha1_deg⟩
    rw [hF.residualBoundary_empty] at ha1_R
    exact Set.notMem_empty ceA1 ha1_R

end CounterexampleThm51

/-! ### 4. Remark on `|D| = 2` and `d = 2` -/

section RemarkTwo

variable {V : Type*}

/-- For any domain `D` of cardinality `2` in a locally finite `d`-regular graph (`2 ≤ d`),
the interior `D \ ∂D` is empty. -/
theorem sdiff_innerBoundary_eq_empty_of_ncard_eq_two {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain G D) (hcard : D.ncard = 2) :
    D \ G.innerBoundary D = ∅ := by
  rw [innerBoundary_eq_self_of_ncard_le hreg hD (by omega), Set.sdiff_self]

/-- For any domain `D` of cardinality `2` in a locally finite `d`-regular graph (`2 ≤ d`),
the interior `D \ ∂D` is empty and hence does not induce a connected subgraph. -/
theorem not_connected_sdiff_innerBoundary_of_ncard_eq_two {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain G D) (hcard : D.ncard = 2) :
    ¬ (G.induce (D \ G.innerBoundary D)).Connected := by
  intro hconn
  obtain ⟨⟨x, hx⟩⟩ := hconn.nonempty
  rw [sdiff_innerBoundary_eq_empty_of_ncard_eq_two hreg hd hD hcard] at hx
  exact Set.notMem_empty x hx

/-- **Remark (`|D| = 2`)**: when `|D| = 2` in a locally finite `d`-regular tree (`2 ≤ d`),
`D` is a full domain, yet condition (g) of Theorem 5.1 fails: `D` cannot be written as
`D₁ ∪ ∂'D₁` for any domain `D₁ ⊆ D`. -/
theorem not_exists_union_outerBoundary_of_ncard_eq_two {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hcard : D.ncard = 2) :
    ¬ ∃ D₁ : Set V, IsDomain T D₁ ∧ D₁ ⊆ D ∧ D = D₁ ∪ T.outerBoundary D₁ := by
  rintro ⟨D₁, hD₁, _, rfl⟩
  have hcardD := (domain_union_outerBoundary hT hreg hd hD₁).2.2.1
  have hpos : 1 ≤ (d - 1) * D₁.ncard := Nat.mul_pos (by omega) hD₁.ncard_pos
  omega

/-- **Remark (`d = 2`)**: every domain `D` of cardinality at least `2` in a locally finite
`2`-regular graph is a full domain. -/
theorem isFullDomain_of_degree_two {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 2) {D : Set V} (hD : IsDomain G D) (h2 : 2 ≤ D.ncard) :
    IsFullDomain G D := by
  rw [isFullDomain_iff_residualBoundary_empty]
  refine ⟨hD, h2, Set.eq_empty_iff_forall_notMem.mpr fun x hxR ↦ ?_⟩
  have hge := (mem_residualBoundary_iff.mp hxR).2
  have hlt := degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg
    (residualBoundary_subset_innerBoundary G D hxR)
  omega

end RemarkTwo

/-! ### 5. Corollary 5.3 and Degree-2 Singleton Counterexample -/

section Corollary53

variable {V : Type*}

/-- **Corollary 5.3 (with `2 ≤ |D|`)**: for any domain `D` with `|D| ≥ 2` and
`|D| ≡ 2 [MOD d - 1]` in a locally finite `d`-regular tree (`2 ≤ d`), `D` is optimal if and
only if `D` is full. -/
theorem isOptimalDomain_iff_isFullDomain_of_modEq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) (hmod : D.ncard ≡ 2 [MOD d - 1]) :
    IsOptimalDomain T D ↔ IsFullDomain T D := by
  rw [isFullDomain_iff_isOptimalDomain_and_modEq hT hreg hd hD h2]
  exact ⟨fun hopt ↦ ⟨hopt, hmod⟩, fun h ↦ h.1⟩

/-- **Corollary 5.3 (for `3 ≤ d`)**: for any domain `D` with `|D| ≡ 2 [MOD d - 1]` in a locally
finite `d`-regular tree with `3 ≤ d`, `D` is optimal if and only if `D` is full. -/
theorem isOptimalDomain_iff_isFullDomain_of_three_le_degree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 3 ≤ d)
    {D : Set V} (hD : IsDomain T D) (hmod : D.ncard ≡ 2 [MOD d - 1]) :
    IsOptimalDomain T D ↔ IsFullDomain T D := by
  have h2 : 2 ≤ D.ncard := by
    by_contra hlt
    have h1 : D.ncard = 1 := by have := hD.ncard_pos; omega
    change D.ncard % (d - 1) = 2 % (d - 1) at hmod
    rw [h1, Nat.mod_eq_of_lt (by omega : 1 < d - 1)] at hmod
    by_cases hd3 : d = 3
    · subst hd3; norm_num at hmod
    · rw [Nat.mod_eq_of_lt (by omega : 2 < d - 1)] at hmod; omega
  exact isOptimalDomain_iff_isFullDomain_of_modEq hT hreg (by omega) hD h2 hmod

/-- **Counterexample to literal Corollary 5.3 at `d = 2`, `|D| = 1`**: in `regularTree 2`, a
singleton domain `D = {[]}` satisfies `|D| = 1 ≡ 2 [MOD 2 - 1]` and is optimal, yet is not a
full domain (since full domains require `|D| ≥ 2`). -/
theorem counterexample_cor5_3_d2_singleton :
    ∃ D : Set (ReducedTreeWord 2),
      IsDomain (regularTree 2) D ∧ D.ncard = 1 ∧ D.ncard ≡ 2 [MOD 2 - 1] ∧
      IsOptimalDomain (regularTree 2) D ∧ ¬ IsFullDomain (regularTree 2) D := by
  let D : Set (ReducedTreeWord 2) := {reducedTreeRoot 2}
  have hD : IsDomain (regularTree 2) D := by
    refine isDomain_iff.mpr ⟨Set.finite_singleton _, ?_⟩
    have _ : Nonempty D := ⟨⟨reducedTreeRoot 2, rfl⟩⟩
    refine Connected.mk fun u v ↦ ?_
    have huv : u = v := Subtype.ext (by rcases u with ⟨_, rfl⟩; rcases v with ⟨_, rfl⟩; rfl)
    exact huv ▸ Reachable.refl u
  have hcard : D.ncard = 1 := Set.ncard_singleton _
  have hmod : D.ncard ≡ 2 [MOD 2 - 1] := Nat.modEq_one
  have hopt : IsOptimalDomain (regularTree 2) D :=
    isOptimalDomain_of_ncard_eq_one (isTree_regularTree 2)
      (isRegularOfDegree_regularTree 2) le_rfl hD hcard
  have hnotF : ¬ IsFullDomain (regularTree 2) D := fun hF ↦ by
    have := hF.two_le_ncard
    omega
  exact ⟨D, hD, hcard, hmod, hopt, hnotF⟩

end Corollary53

end Papers.arxiv_2604_18769
