module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Xu, Vinayak Jagadish, "Convexity and
   non-Markovianity of Weyl Maps", arXiv:2605.23852 (v1), https://arxiv.org/abs/2605.23852.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Phase-Space Subgroups, Hermite Normal Form, and Symplectic Duality

Classification of additive subgroups of the finite discrete phase space
$\mathbb{Z}_d \times \mathbb{Z}_d$ via upper-triangular Hermite normal form (HNF) matrices,
trichotomy into cyclic, split rank-$2$, and non-split rank-$2$ families, symplectic inner product
and character orthogonality on $\mathbb{Z}_d \times \mathbb{Z}_d$, symplectic dual subgroup
involution and cardinality duality, and exact subgroup counting with maximality at order $K = d$.

## Main declarations

- `Papers.arxiv_2605_23852.PhaseSpace`, `Papers.arxiv_2605_23852.IsValidHNF`,
  `Papers.arxiv_2605_23852.hnfSubgroup`, `Papers.arxiv_2605_23852.hnfSubgroup_mem_iff`,
  `Papers.arxiv_2605_23852.card_hnfSubgroup_mul`, `Papers.arxiv_2605_23852.card_hnfSubgroup`,
  `Papers.arxiv_2605_23852.existsUnique_hnf`:
  Hermite normal form parameterization, order formula, and unique classification of subgroups.
- `Papers.arxiv_2605_23852.hnfThreshold`, `Papers.arxiv_2605_23852.IsHNFType1`,
  `Papers.arxiv_2605_23852.IsHNFType2`, `Papers.arxiv_2605_23852.IsHNFType3`,
  `Papers.arxiv_2605_23852.hnf_trichotomy`,
  `Papers.arxiv_2605_23852.hnfSubgroup_eq_zmultiples_of_type1`,
  `Papers.arxiv_2605_23852.card_hnfSubgroup_of_type1`,
  `Papers.arxiv_2605_23852.hnfSubgroup_eq_prod_of_type2`,
  `Papers.arxiv_2605_23852.four_le_of_type3`, `Papers.arxiv_2605_23852.remark1_type3_witness`:
  three-way structural classification and minimal non-split rank-$2$ witness in dimension $4$.
- `Papers.arxiv_2605_23852.sympInner`, `Papers.arxiv_2605_23852.sympDual`,
  `Papers.arxiv_2605_23852.sum_rootOfUnity_sympInner_univ`,
  `Papers.arxiv_2605_23852.sum_rootOfUnity_sympInner_subgroup`,
  `Papers.arxiv_2605_23852.card_mul_card_sympDual`,
  `Papers.arxiv_2605_23852.sympDual_sympDual`, `Papers.arxiv_2605_23852.sympDual_anti`,
  `Papers.arxiv_2605_23852.sympDual_sup`:
  symplectic pairing, root-of-unity character orthogonality, and symplectic dual lattice laws.
- `Papers.arxiv_2605_23852.hnfDiagSet`, `Papers.arxiv_2605_23852.subgroupCount`,
  `Papers.arxiv_2605_23852.subgroupCount_eq_sum_gcd`,
  `Papers.arxiv_2605_23852.subgroupCount_le_subgroupCount_self`,
  `Papers.arxiv_2605_23852.subgroupCount_self_eq_sigma`,
  `Papers.arxiv_2605_23852.subgroupCount_self_eq_prod_primeFactors`:
  exact subgroup count for order $K \mid d^2$ and maximality at $K = d$ with $\sigma_1(d)$.

## Source correspondence

- `Final.tex` (`arXiv:2605.23852v1`, Section II.C and
  Appendices A–B):
  - `\label{lem:HNF}` and `\label{sec:AppendixA}` (Eqs. `\eqref{eq:HNF}`–`\eqref{eq:G-general}`):
    `IsValidHNF`, `hnfSubgroup`, `hnfSubgroup_mem_iff`, `card_hnfSubgroup_mul`,
    `card_hnfSubgroup`, `existsUnique_hnf`.
  - Eqs. `\eqref{eq:Type1-condition}`–`\eqref{eq:Type3-condition}` and Remark 1:
    `hnfThreshold`, `IsHNFType1`, `IsHNFType2`, `IsHNFType3`, `hnf_trichotomy`,
    `hnfSubgroup_eq_zmultiples_of_type1`, `card_hnfSubgroup_of_type1`,
    `hnfSubgroup_eq_prod_of_type2`, `four_le_of_type3`, `remark1_type3_witness`.
  - Eqs. `\eqref{symplectic_inner_product}`–`\eqref{symplectic_dual_subgroup}`:
    `sympInner`, `sympDual`, `sum_rootOfUnity_sympInner_univ`,
    `sum_rootOfUnity_sympInner_subgroup`, `card_mul_card_sympDual`, `sympDual_sympDual`,
    `sympDual_anti`, `sympDual_sup`.
  - `\label{lem:counting_general}` and `\label{sec:AppendixB}` (Eq. `\eqref{eq:total_K}`):
    `hnfDiagSet`, `subgroupCount`, `subgroupCount_eq_sum_gcd`,
    `subgroupCount_le_subgroupCount_self`, `subgroupCount_self_eq_sigma`,
    `subgroupCount_self_eq_prod_primeFactors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23852

/-! ### Section 1: Discrete Phase Space and Hermite Normal Form -/

/-- The finite discrete phase space $\mathbb{Z}_d \times \mathbb{Z}_d$. -/
abbrev PhaseSpace (d : ℕ) := ZMod d × ZMod d

/-- Validity predicate for upper-triangular Hermite normal form parameters $(m, w, n)$
modulo $d$: $m \mid d$, $n \mid d$, $0 \le w < n$, and $n \mid w (d / m)$. -/
def IsValidHNF (d m w n : ℕ) : Prop :=
  m ∣ d ∧ n ∣ d ∧ w < n ∧ n ∣ w * (d / m)

/-- Unfolding lemma for `IsValidHNF`. -/
theorem isValidHNF_def (d m w n : ℕ) :
    IsValidHNF d m w n ↔ m ∣ d ∧ n ∣ d ∧ w < n ∧ n ∣ w * (d / m) := by rfl

/-- Additive subgroup of `PhaseSpace d` generated by the HNF rows $(m, w)$ and $(0, n)$. -/
def hnfSubgroup (d m w n : ℕ) : AddSubgroup (PhaseSpace d) :=
  AddSubgroup.closure {((m : ZMod d), (w : ZMod d)), (0, (n : ZMod d))}

/-- Unfolding lemma for `hnfSubgroup`. -/
theorem hnfSubgroup_def (d m w n : ℕ) :
    hnfSubgroup d m w n =
      AddSubgroup.closure {((m : ZMod d), (w : ZMod d)), (0, (n : ZMod d))} := by rfl

private lemma isValidHNF_pos {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    0 < d ∧ 0 < m ∧ 0 < n ∧ 0 < d / m ∧ 0 < d / n := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos h.1 hd
  have hn : 0 < n := Nat.pos_of_dvd_of_pos h.2.1 hd
  exact ⟨hd, hm, hn, Nat.div_pos (Nat.le_of_dvd hd h.1) hm,
    Nat.div_pos (Nat.le_of_dvd hd h.2.1) hn⟩

private def hnfElem (d m w n : ℕ) (u : Fin (d / m)) (v : Fin (d / n)) : PhaseSpace d :=
  ((m : ZMod d) * (u.1 : ZMod d),
    (w : ZMod d) * (u.1 : ZMod d) + (n : ZMod d) * (v.1 : ZMod d))

private lemma hnfElem_injective {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    Function.Injective (fun p : Fin (d / m) × Fin (d / n) ↦ hnfElem d m w n p.1 p.2) := by
  obtain ⟨_, hm, hn, _, _⟩ := isValidHNF_pos h
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have h1 : (m : ZMod d) * (u₁.1 : ZMod d) = (m : ZMod d) * (u₂.1 : ZMod d) :=
    congrArg Prod.fst heq
  have h1' : ((m * u₁.1 : ℕ) : ZMod d) = ((m * u₂.1 : ℕ) : ZMod d) := by
    simpa [Nat.cast_mul] using h1
  have hu1_lt : m * u₁.1 < d := by
    calc m * u₁.1 < m * (d / m) := Nat.mul_lt_mul_of_pos_left u₁.2 hm
      _ = d := Nat.mul_div_cancel' h.1
  have hu2_lt : m * u₂.1 < d := by
    calc m * u₂.1 < m * (d / m) := Nat.mul_lt_mul_of_pos_left u₂.2 hm
      _ = d := Nat.mul_div_cancel' h.1
  have hu_eq : u₁ = u₂ := by
    have hval := congrArg ZMod.val h1'
    rw [ZMod.val_natCast_of_lt hu1_lt, ZMod.val_natCast_of_lt hu2_lt] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm hval)
  subst hu_eq
  have h2 : (w : ZMod d) * (u₁.1 : ZMod d) + (n : ZMod d) * (v₁.1 : ZMod d) =
      (w : ZMod d) * (u₁.1 : ZMod d) + (n : ZMod d) * (v₂.1 : ZMod d) :=
    congrArg Prod.snd heq
  have h2' : ((n * v₁.1 : ℕ) : ZMod d) = ((n * v₂.1 : ℕ) : ZMod d) := by
    simpa [Nat.cast_mul] using add_left_cancel h2
  have hv1_lt : n * v₁.1 < d := by
    calc n * v₁.1 < n * (d / n) := Nat.mul_lt_mul_of_pos_left v₁.2 hn
      _ = d := Nat.mul_div_cancel' h.2.1
  have hv2_lt : n * v₂.1 < d := by
    calc n * v₂.1 < n * (d / n) := Nat.mul_lt_mul_of_pos_left v₂.2 hn
      _ = d := Nat.mul_div_cancel' h.2.1
  have hv_eq : v₁ = v₂ := by
    have hval := congrArg ZMod.val h2'
    rw [ZMod.val_natCast_of_lt hv1_lt, ZMod.val_natCast_of_lt hv2_lt] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn hval)
  exact Prod.ext rfl hv_eq

private def hnfCarrierSubmonoid {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    AddSubmonoid (PhaseSpace d) where
  carrier := {x : PhaseSpace d | ∃ (u : Fin (d / m)) (v : Fin (d / n)), x = hnfElem d m w n u v}
  zero_mem' := ⟨⟨0, (isValidHNF_pos h).2.2.2.1⟩, ⟨0, (isValidHNF_pos h).2.2.2.2⟩, by
    ext <;> simp [hnfElem]⟩
  add_mem' := by
    obtain ⟨_, _, _, hdm, hdn⟩ := isValidHNF_pos h
    rintro x₁ x₂ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
    let qu : ℕ := (u₁.1 + u₂.1) / (d / m)
    let u' : Fin (d / m) := ⟨(u₁.1 + u₂.1) % (d / m), Nat.mod_lt _ hdm⟩
    obtain ⟨c, hc⟩ := h.2.2.2
    let qv : ℕ := (c * qu + v₁.1 + v₂.1) / (d / n)
    let v' : Fin (d / n) := ⟨(c * qu + v₁.1 + v₂.1) % (d / n), Nat.mod_lt _ hdn⟩
    refine ⟨u', v', Prod.ext ?_ ?_⟩
    · have hnat : m * (u₁.1 + u₂.1) = d * qu + m * u'.1 := by
        calc m * (u₁.1 + u₂.1)
            = m * ((d / m) * qu + u'.1) := by rw [Nat.div_add_mod]
          _ = (m * (d / m)) * qu + m * u'.1 := by ring
          _ = d * qu + m * u'.1 := by rw [Nat.mul_div_cancel' h.1]
      have hcast := congrArg (Nat.cast : ℕ → ZMod d) hnat
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
      simpa [hnfElem, mul_add] using hcast
    · have hnat : (w * u₁.1 + n * v₁.1) + (w * u₂.1 + n * v₂.1) =
          d * qv + (w * u'.1 + n * v'.1) := by
        calc (w * u₁.1 + n * v₁.1) + (w * u₂.1 + n * v₂.1)
            = w * (u₁.1 + u₂.1) + n * (v₁.1 + v₂.1) := by ring
          _ = w * ((d / m) * qu + u'.1) + n * (v₁.1 + v₂.1) := by rw [Nat.div_add_mod]
          _ = (w * (d / m)) * qu + w * u'.1 + n * (v₁.1 + v₂.1) := by ring
          _ = (n * c) * qu + w * u'.1 + n * (v₁.1 + v₂.1) := by rw [hc]
          _ = w * u'.1 + n * (c * qu + v₁.1 + v₂.1) := by ring
          _ = w * u'.1 + n * ((d / n) * qv + v'.1) := by rw [Nat.div_add_mod]
          _ = (n * (d / n)) * qv + (w * u'.1 + n * v'.1) := by ring
          _ = d * qv + (w * u'.1 + n * v'.1) := by rw [Nat.mul_div_cancel' h.2.1]
      have hcast := congrArg (Nat.cast : ℕ → ZMod d) hnat
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
      simpa [hnfElem, mul_add, add_assoc, add_left_comm, add_comm] using hcast

private def hnfCarrierSubgroup {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    AddSubgroup (PhaseSpace d) :=
  { hnfCarrierSubmonoid h with
    neg_mem' := by
      intro x hx
      have hd : 0 < d := (isValidHNF_pos h).1
      have hns : (d - 1) • x ∈ hnfCarrierSubmonoid h :=
        (hnfCarrierSubmonoid h).nsmul_mem hx (d - 1)
      have hsum : (d - 1) • x + x = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel hd]
        ext <;> simp [nsmul_eq_mul]
      rwa [neg_eq_of_add_eq_zero_left hsum] }

/-- Explicit membership characterization of `hnfSubgroup d m w n` via bounded coordinates
`u : Fin (d / m)` and `v : Fin (d / n)`. -/
theorem hnfSubgroup_mem_iff {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n)
    (x : PhaseSpace d) :
    x ∈ hnfSubgroup d m w n ↔
      ∃ (u : Fin (d / m)) (v : Fin (d / n)),
        x = ((m : ZMod d) * (u.1 : ZMod d),
          (w : ZMod d) * (u.1 : ZMod d) + (n : ZMod d) * (v.1 : ZMod d)) := by
  obtain ⟨_, _, _, hdm, hdn⟩ := isValidHNF_pos h
  constructor
  · intro hx
    have hle : hnfSubgroup d m w n ≤ hnfCarrierSubgroup h := by
      rw [hnfSubgroup_def, AddSubgroup.closure_le]
      rintro y (rfl | rfl)
      · by_cases h1 : 1 < d / m
        · refine ⟨⟨1, h1⟩, ⟨0, hdn⟩, ?_⟩
          simp [hnfElem]
        · have hdm1 : d / m = 1 := by omega
          have hmd : m = d := by
            have := Nat.mul_div_cancel' h.1
            rw [hdm1, mul_one] at this
            exact this
          have hnw : n ∣ w := by simpa [hdm1] using h.2.2.2
          have hw0 : w = 0 := Nat.eq_zero_of_dvd_of_lt hnw h.2.2.1
          subst hmd hw0
          refine ⟨⟨0, hdm⟩, ⟨0, hdn⟩, ?_⟩
          ext <;> simp [hnfElem]
      · by_cases h1 : 1 < d / n
        · refine ⟨⟨0, hdm⟩, ⟨1, h1⟩, ?_⟩
          simp [hnfElem]
        · have hdn1 : d / n = 1 := by omega
          have hnd : n = d := by
            have := Nat.mul_div_cancel' h.2.1
            rw [hdn1, mul_one] at this
            exact this
          subst hnd
          refine ⟨⟨0, hdm⟩, ⟨0, hdn⟩, ?_⟩
          ext <;> simp [hnfElem]
    exact hle hx
  · rintro ⟨u, v, rfl⟩
    have hgen1 : ((m : ZMod d), (w : ZMod d)) ∈ hnfSubgroup d m w n :=
      AddSubgroup.subset_closure (by simp)
    have hgen2 : ((0 : ZMod d), (n : ZMod d)) ∈ hnfSubgroup d m w n :=
      AddSubgroup.subset_closure (by simp)
    have hcomb : u.1 • ((m : ZMod d), (w : ZMod d)) + v.1 • ((0 : ZMod d), (n : ZMod d)) ∈
        hnfSubgroup d m w n :=
      add_mem (nsmul_mem hgen1 u.1) (nsmul_mem hgen2 v.1)
    convert hcomb using 1
    ext <;> simp [nsmul_eq_mul, mul_comm]

/-- Product identity `Nat.card (hnfSubgroup d m w n) * (m * n) = d ^ 2`. -/
theorem card_hnfSubgroup_mul {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    Nat.card (hnfSubgroup d m w n) * (m * n) = d ^ 2 := by
  let f : Fin (d / m) × Fin (d / n) → hnfSubgroup d m w n := fun p ↦
    ⟨hnfElem d m w n p.1 p.2, (hnfSubgroup_mem_iff h _).mpr ⟨p.1, p.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun p₁ p₂ hp ↦ hnfElem_injective h (congrArg Subtype.val hp), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨u, v, rfl⟩ := (hnfSubgroup_mem_iff h x).mp hx
    exact ⟨(u, v), rfl⟩
  have hcard : Nat.card (hnfSubgroup d m w n) = (d / m) * (d / n) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  calc (d / m) * (d / n) * (m * n)
      = (m * (d / m)) * (n * (d / n)) := by ring
    _ = d * d := by rw [Nat.mul_div_cancel' h.1, Nat.mul_div_cancel' h.2.1]
    _ = d ^ 2 := (sq d).symm

/-- Order formula `Nat.card (hnfSubgroup d m w n) = d ^ 2 / (m * n)` for valid HNF parameters. -/
theorem card_hnfSubgroup {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    Nat.card (hnfSubgroup d m w n) = d ^ 2 / (m * n) := by
  obtain ⟨_, hm, hn, _, _⟩ := isValidHNF_pos h
  rw [← card_hnfSubgroup_mul h, Nat.mul_div_cancel _ (Nat.mul_pos hm hn)]

private lemma exists_dvd_zmultiples_eq {d : ℕ} [NeZero d] (K : AddSubgroup (ZMod d)) :
    ∃ m : ℕ, m ∣ d ∧ K = AddSubgroup.zmultiples (m : ZMod d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hex : ∃ k : ℕ, 0 < k ∧ (k : ZMod d) ∈ K := ⟨d, hd, by simp⟩
  classical
  let m : ℕ := Nat.find hex
  obtain ⟨hm_pos, hm_mem⟩ := Nat.find_spec hex
  have hm_dvd : m ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hmod
    have hrem_pos : 0 < d % m := Nat.pos_of_ne_zero hmod
    have hrem_mem : ((d % m : ℕ) : ZMod d) ∈ K := by
      have hdecomp : (d / m) • (m : ZMod d) + ((d % m : ℕ) : ZMod d) = 0 := by
        have hnat := Nat.div_add_mod d m
        have hcast := congrArg (Nat.cast : ℕ → ZMod d) hnat
        simpa [nsmul_eq_mul, mul_comm] using hcast
      have hneg : ((d % m : ℕ) : ZMod d) = -((d / m) • (m : ZMod d)) :=
        eq_neg_of_add_eq_zero_right hdecomp
      rw [hneg]
      exact neg_mem (nsmul_mem hm_mem (d / m))
    exact Nat.find_min hex (Nat.mod_lt d hm_pos) ⟨hrem_pos, hrem_mem⟩
  refine ⟨m, hm_dvd, le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr hm_mem)⟩
  intro z hz
  let k : ℕ := z.val
  have hk_mem : (k : ZMod d) ∈ K := by simpa [k, ZMod.natCast_zmod_val] using hz
  have hk_mod : k % m = 0 := by
    by_contra hmod
    have hrem_pos : 0 < k % m := Nat.pos_of_ne_zero hmod
    have hrem_mem : ((k % m : ℕ) : ZMod d) ∈ K := by
      have hdecomp : (k / m) • (m : ZMod d) + ((k % m : ℕ) : ZMod d) = (k : ZMod d) := by
        have hnat := Nat.div_add_mod k m
        have hcast := congrArg (Nat.cast : ℕ → ZMod d) hnat
        simpa [nsmul_eq_mul, mul_comm] using hcast
      have hsub : ((k % m : ℕ) : ZMod d) = (k : ZMod d) - (k / m) • (m : ZMod d) :=
        eq_sub_of_add_eq' hdecomp
      rw [hsub]
      exact sub_mem hk_mem (nsmul_mem hm_mem (k / m))
    exact Nat.find_min hex (Nat.mod_lt k hm_pos) ⟨hrem_pos, hrem_mem⟩
  have hk_eq : k = m * (k / m) := by
    have := Nat.div_add_mod k m
    rw [hk_mod, add_zero] at this
    exact this.symm
  rw [← ZMod.natCast_zmod_val z]
  change (k : ZMod d) ∈ AddSubgroup.zmultiples (m : ZMod d)
  rw [hk_eq, Nat.cast_mul]
  refine ⟨((k / m : ℕ) : ℤ), ?_⟩
  dsimp only
  rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]

private lemma card_vertical_slice_hnf {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    Nat.card ((hnfSubgroup d m w n).comap (AddMonoidHom.inr (ZMod d) (ZMod d))) = d / n := by
  obtain ⟨_, hm, hn, hdm, hdn⟩ := isValidHNF_pos h
  let K₂ := (hnfSubgroup d m w n).comap (AddMonoidHom.inr (ZMod d) (ZMod d))
  let f : Fin (d / n) → K₂ := fun v ↦
    ⟨(n : ZMod d) * (v.1 : ZMod d), by
      change ((0 : ZMod d), (n : ZMod d) * (v.1 : ZMod d)) ∈ hnfSubgroup d m w n
      rw [hnfSubgroup_mem_iff h]
      exact ⟨⟨0, hdm⟩, v, by simp⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ hv
      have h1 : ((n * v₁.1 : ℕ) : ZMod d) = ((n * v₂.1 : ℕ) : ZMod d) := by
        simpa [f, Nat.cast_mul] using congrArg Subtype.val hv
      have hv1_lt : n * v₁.1 < d := by
        calc n * v₁.1 < n * (d / n) := Nat.mul_lt_mul_of_pos_left v₁.2 hn
          _ = d := Nat.mul_div_cancel' h.2.1
      have hv2_lt : n * v₂.1 < d := by
        calc n * v₂.1 < n * (d / n) := Nat.mul_lt_mul_of_pos_left v₂.2 hn
          _ = d := Nat.mul_div_cancel' h.2.1
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hv1_lt, ZMod.val_natCast_of_lt hv2_lt] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn hval)
    · rintro ⟨y, hy⟩
      change ((0 : ZMod d), y) ∈ hnfSubgroup d m w n at hy
      obtain ⟨u, v, huv⟩ := (hnfSubgroup_mem_iff h _).mp hy
      have hu0 : ((m * u.1 : ℕ) : ZMod d) = 0 := by
        simpa [Nat.cast_mul] using (congrArg Prod.fst huv).symm
      have hu_lt : m * u.1 < d := by
        calc m * u.1 < m * (d / m) := Nat.mul_lt_mul_of_pos_left u.2 hm
          _ = d := Nat.mul_div_cancel' h.1
      have hu_val := congrArg ZMod.val hu0
      rw [ZMod.val_natCast_of_lt hu_lt, ZMod.val_zero] at hu_val
      have hu_zero : u.1 = 0 := (mul_eq_zero.mp hu_val).resolve_left hm.ne'
      refine ⟨v, Subtype.ext ?_⟩
      have hy_eq := congrArg Prod.snd huv
      simpa [f, hu_zero] using hy_eq.symm
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every additive subgroup of `PhaseSpace d` admits a unique Hermite normal form
representation `(m, w, n)` satisfying `IsValidHNF d m w n`. -/
theorem existsUnique_hnf {d : ℕ} [NeZero d] (G : AddSubgroup (PhaseSpace d)) :
    ∃! p : ℕ × ℕ × ℕ, IsValidHNF d p.1 p.2.1 p.2.2 ∧ hnfSubgroup d p.1 p.2.1 p.2.2 = G := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let K₁ : AddSubgroup (ZMod d) := G.map (AddMonoidHom.fst (ZMod d) (ZMod d))
  let K₂ : AddSubgroup (ZMod d) := G.comap (AddMonoidHom.inr (ZMod d) (ZMod d))
  obtain ⟨m, hm_dvd, hK₁⟩ := exists_dvd_zmultiples_eq K₁
  obtain ⟨n, hn_dvd, hK₂⟩ := exists_dvd_zmultiples_eq K₂
  have hm_mem : (m : ZMod d) ∈ K₁ := by rw [hK₁]; exact AddSubgroup.mem_zmultiples _
  obtain ⟨⟨x₀, y₀⟩, hxy₀_mem, hx₀_eq⟩ := hm_mem
  change x₀ = (m : ZMod d) at hx₀_eq
  subst hx₀_eq
  have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn_dvd hd
  let w : ℕ := y₀.val % n
  have hw_lt : w < n := Nat.mod_lt _ hn_pos
  have hn_mem : ((0 : ZMod d), (n : ZMod d)) ∈ G := by
    have : (n : ZMod d) ∈ K₂ := by rw [hK₂]; exact AddSubgroup.mem_zmultiples _
    exact this
  have hmw_mem : ((m : ZMod d), (w : ZMod d)) ∈ G := by
    have hy₀_decomp : (y₀.val / n) • (n : ZMod d) + (w : ZMod d) = y₀ := by
      have hnat := Nat.div_add_mod y₀.val n
      have hcast := congrArg (Nat.cast : ℕ → ZMod d) hnat
      simpa [w, nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val] using hcast
    have hdiff : ((m : ZMod d), y₀) - (y₀.val / n) • ((0 : ZMod d), (n : ZMod d)) =
        ((m : ZMod d), (w : ZMod d)) := by
      ext
      · simp
      · change y₀ - (y₀.val / n) • (n : ZMod d) = (w : ZMod d)
        rw [sub_eq_iff_eq_add, add_comm, hy₀_decomp]
    rw [← hdiff]
    exact sub_mem hxy₀_mem (nsmul_mem hn_mem (y₀.val / n))
  have hwdm_dvd : n ∣ w * (d / m) := by
    have hmul_mem : (d / m) • ((m : ZMod d), (w : ZMod d)) ∈ G := nsmul_mem hmw_mem (d / m)
    have hmul_eq : (d / m) • ((m : ZMod d), (w : ZMod d)) =
        (0, ((w * (d / m) : ℕ) : ZMod d)) := by
      ext
      · have : (d / m) * m = d := Nat.div_mul_cancel hm_dvd
        simp [nsmul_eq_mul, ← Nat.cast_mul, this]
      · simp [nsmul_eq_mul, Nat.cast_mul, mul_comm]
    rw [hmul_eq] at hmul_mem
    have hmem_K₂ : ((w * (d / m) : ℕ) : ZMod d) ∈ K₂ := hmul_mem
    rw [hK₂, AddSubgroup.mem_zmultiples_iff] at hmem_K₂
    obtain ⟨k, hk⟩ := hmem_K₂
    have hhom := congrArg (ZMod.castHom hn_dvd (ZMod n)) hk.symm
    simp only [map_natCast, map_zsmul, ZMod.natCast_self, zsmul_zero] at hhom
    have hval := congrArg ZMod.val hhom
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact Nat.dvd_of_mod_eq_zero hval
  have hvalid : IsValidHNF d m w n := ⟨hm_dvd, hn_dvd, hw_lt, hwdm_dvd⟩
  have hG_eq : hnfSubgroup d m w n = G := by
    refine le_antisymm ?_ ?_
    · rw [hnfSubgroup_def, AddSubgroup.closure_le]
      rintro z (rfl | rfl)
      · exact hmw_mem
      · exact hn_mem
    · rintro ⟨x, y⟩ hxy
      have hx_K₁ : x ∈ K₁ := ⟨(x, y), hxy, rfl⟩
      rw [hK₁, AddSubgroup.mem_zmultiples_iff] at hx_K₁
      obtain ⟨a, rfl⟩ := hx_K₁
      have hrem : (a • (m : ZMod d), y) - a • ((m : ZMod d), (w : ZMod d)) ∈ G :=
        sub_mem hxy (zsmul_mem hmw_mem a)
      have hrem_eq : (a • (m : ZMod d), y) - a • ((m : ZMod d), (w : ZMod d)) =
          (0, y - a • (w : ZMod d)) := by
        ext <;> simp
      rw [hrem_eq] at hrem
      have hy_K₂ : y - a • (w : ZMod d) ∈ K₂ := hrem
      rw [hK₂, AddSubgroup.mem_zmultiples_iff] at hy_K₂
      obtain ⟨b, hb⟩ := hy_K₂
      have hdecomp : (a • (m : ZMod d), y) =
          a • ((m : ZMod d), (w : ZMod d)) + b • ((0 : ZMod d), (n : ZMod d)) := by
        ext
        · simp
        · change y = a • (w : ZMod d) + b • (n : ZMod d)
          rw [add_comm, eq_add_of_sub_eq hb.symm]
      rw [hdecomp]
      exact add_mem
        (zsmul_mem (AddSubgroup.subset_closure (by simp)) a)
        (zsmul_mem (AddSubgroup.subset_closure (by simp)) b)
  refine ⟨(m, w, n), ⟨hvalid, hG_eq⟩, ?_⟩
  rintro ⟨m', w', n'⟩ ⟨hvalid', hG_eq'⟩
  have heq : hnfSubgroup d m' w' n' = hnfSubgroup d m w n := hG_eq'.trans hG_eq.symm
  have hn_eq : n' = n := by
    have hslice := congrArg (AddSubgroup.comap (AddMonoidHom.inr (ZMod d) (ZMod d))) heq
    have hcard := congrArg (fun H : AddSubgroup (ZMod d) ↦ Nat.card H) hslice
    rw [card_vertical_slice_hnf hvalid', card_vertical_slice_hnf hvalid] at hcard
    have hmul : n' * (d / n') = n * (d / n) :=
      (Nat.mul_div_cancel' hvalid'.2.1).trans (Nat.mul_div_cancel' hvalid.2.1).symm
    rw [hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right (isValidHNF_pos hvalid).2.2.2.2 hmul
  subst hn_eq
  have hm_eq : m' = m := by
    have hmul1 := card_hnfSubgroup_mul hvalid'
    have hmul2 := card_hnfSubgroup_mul hvalid
    rw [heq] at hmul1
    have hprod : m' * n' = m * n' :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul1.trans hmul2.symm)
    exact Nat.eq_of_mul_eq_mul_right (isValidHNF_pos hvalid).2.2.1 hprod
  subst hm_eq
  have hw_eq : w' = w := by
    by_cases hdm1 : d / m' = 1
    · have hw'0 : w' = 0 :=
        Nat.eq_zero_of_dvd_of_lt (by simpa [hdm1] using hvalid'.2.2.2) hvalid'.2.2.1
      have hw0 : w = 0 :=
        Nat.eq_zero_of_dvd_of_lt (by simpa [hdm1] using hvalid.2.2.2) hvalid.2.2.1
      exact hw'0.trans hw0.symm
    · have hdm_gt1 : 1 < d / m' := by
        have := (isValidHNF_pos hvalid).2.2.2.1
        omega
      have hmem' : ((m' : ZMod d), (w' : ZMod d)) ∈ hnfSubgroup d m' w n' := by
        rw [← heq]
        exact AddSubgroup.subset_closure (by simp)
      obtain ⟨u, v, huv⟩ := (hnfSubgroup_mem_iff hvalid _).mp hmem'
      have hu1 : ((m' * 1 : ℕ) : ZMod d) = ((m' * u.1 : ℕ) : ZMod d) := by
        simpa [Nat.cast_mul] using congrArg Prod.fst huv
      have hm'_pos : 0 < m' := (isValidHNF_pos hvalid).2.1
      have h1_lt : m' * 1 < d := by
        calc m' * 1 < m' * (d / m') := Nat.mul_lt_mul_of_pos_left hdm_gt1 hm'_pos
          _ = d := Nat.mul_div_cancel' hvalid.1
      have hu_lt : m' * u.1 < d := by
        calc m' * u.1 < m' * (d / m') := Nat.mul_lt_mul_of_pos_left u.2 hm'_pos
          _ = d := Nat.mul_div_cancel' hvalid.1
      have hu_val := congrArg ZMod.val hu1
      rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt hu_lt] at hu_val
      have hu_eq : u.1 = 1 := (Nat.eq_of_mul_eq_mul_left hm'_pos hu_val).symm
      have hw_cast : ((w' : ℕ) : ZMod d) = ((w + n' * v.1 : ℕ) : ZMod d) := by
        have := congrArg Prod.snd huv
        simpa [hu_eq, Nat.cast_add, Nat.cast_mul] using this
      have hn'_pos : 0 < n' := (isValidHNF_pos hvalid).2.2.1
      have hw'_lt_d : w' < d := lt_of_lt_of_le hvalid'.2.2.1 (Nat.le_of_dvd hd hvalid.2.1)
      have hwv_lt_d : w + n' * v.1 < d := by
        calc w + n' * v.1 < n' + n' * v.1 := Nat.add_lt_add_right hvalid.2.2.1 _
          _ = n' * (v.1 + 1) := by ring
          _ ≤ n' * (d / n') := Nat.mul_le_mul_left n' v.2
          _ = d := Nat.mul_div_cancel' hvalid.2.1
      have hw_val := congrArg ZMod.val hw_cast
      rw [ZMod.val_natCast_of_lt hw'_lt_d, ZMod.val_natCast_of_lt hwv_lt_d] at hw_val
      have hv0 : v.1 = 0 := by
        by_contra hv_ne
        have hv1 : 1 ≤ v.1 := Nat.pos_of_ne_zero hv_ne
        have hle_n : n' ≤ w + n' * v.1 := by
          calc n' = n' * 1 := (mul_one n').symm
            _ ≤ n' * v.1 := Nat.mul_le_mul_left n' hv1
            _ ≤ w + n' * v.1 := Nat.le_add_left _ _
        have hlt_n : w' < n' := hvalid'.2.2.1
        linarith
      simpa [hv0] using hw_val
  simp [hw_eq]

/-! ### Section 2: Three-Way Structural Classification of HNF Subgroups -/

/-- Redundancy threshold $\nu = \gcd(w (d / m), d)$ governing whether the second HNF generator
$(0, n)$ is redundant. -/
def hnfThreshold (d m w : ℕ) : ℕ :=
  Nat.gcd (w * (d / m)) d

/-- Unfolding lemma for `hnfThreshold`. -/
theorem hnfThreshold_def (d m w : ℕ) :
    hnfThreshold d m w = Nat.gcd (w * (d / m)) d := by rfl

/-- Type 1 (cyclic) HNF parameters: $n = \nu$. -/
def IsHNFType1 (d m w n : ℕ) : Prop :=
  n = hnfThreshold d m w

/-- Unfolding lemma for `IsHNFType1`. -/
theorem isHNFType1_def (d m w n : ℕ) :
    IsHNFType1 d m w n ↔ n = hnfThreshold d m w := by rfl

/-- Type 2 (split rank-2) HNF parameters: $w = 0$ and $n < d$. -/
def IsHNFType2 (d _m w n : ℕ) : Prop :=
  w = 0 ∧ n < d

/-- Unfolding lemma for `IsHNFType2`. -/
theorem isHNFType2_def (d m w n : ℕ) :
    IsHNFType2 d m w n ↔ w = 0 ∧ n < d := by rfl

/-- Type 3 (non-split rank-2) HNF parameters: $w \neq 0$ and $n < \nu$. -/
def IsHNFType3 (d m w n : ℕ) : Prop :=
  w ≠ 0 ∧ n < hnfThreshold d m w

/-- Unfolding lemma for `IsHNFType3`. -/
theorem isHNFType3_def (d m w n : ℕ) :
    IsHNFType3 d m w n ↔ w ≠ 0 ∧ n < hnfThreshold d m w := by rfl

/-- Every valid HNF triple $(m, w, n)$ belongs to Type 1, Type 2, or Type 3. -/
theorem hnf_trichotomy {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n) :
    IsHNFType1 d m w n ∨ IsHNFType2 d m w n ∨ IsHNFType3 d m w n := by
  have hd : 0 < d := (isValidHNF_pos h).1
  have hn_dvd : n ∣ hnfThreshold d m w := Nat.dvd_gcd h.2.2.2 h.2.1
  have hnu_pos : 0 < hnfThreshold d m w := Nat.gcd_pos_of_pos_right _ hd
  rcases eq_or_lt_of_le (Nat.le_of_dvd hnu_pos hn_dvd) with h_eq | h_lt
  · exact Or.inl h_eq
  · by_cases hw : w = 0
    · refine Or.inr (Or.inl ⟨hw, ?_⟩)
      simpa [hnfThreshold, hw] using h_lt
    · exact Or.inr (Or.inr ⟨hw, h_lt⟩)

/-- Type 1 and Type 2 HNF conditions are mutually exclusive. -/
theorem isHNFType1_not_type2 {d m w n : ℕ} (h1 : IsHNFType1 d m w n) (h2 : IsHNFType2 d m w n) :
    False := by
  rcases h2 with ⟨rfl, hn⟩
  have heq : n = d := by simpa [IsHNFType1, hnfThreshold] using h1
  omega

/-- Type 1 and Type 3 HNF conditions are mutually exclusive. -/
theorem isHNFType1_not_type3 {d m w n : ℕ} (h1 : IsHNFType1 d m w n) (h3 : IsHNFType3 d m w n) :
    False := by
  have : n = hnfThreshold d m w := h1
  have : n < hnfThreshold d m w := h3.2
  omega

/-- Type 2 and Type 3 HNF conditions are mutually exclusive. -/
theorem isHNFType2_not_type3 {d m w n : ℕ} (h2 : IsHNFType2 d m w n) (h3 : IsHNFType3 d m w n) :
    False :=
  h3.1 h2.1

/-- For Type 1 HNF parameters, the subgroup is cyclic and generated by $(m, w)$. -/
theorem hnfSubgroup_eq_zmultiples_of_type1 {d m w n : ℕ} (h : IsValidHNF d m w n)
    (ht : IsHNFType1 d m w n) :
    hnfSubgroup d m w n = AddSubgroup.zmultiples ((m : ZMod d), (w : ZMod d)) := by
  refine le_antisymm ?_ ?_
  · rw [hnfSubgroup_def, AddSubgroup.closure_le]
    rintro z (rfl | rfl)
    · exact AddSubgroup.mem_zmultiples _
    · change ((0 : ZMod d), (n : ZMod d)) ∈ AddSubgroup.zmultiples ((m : ZMod d), (w : ZMod d))
      rw [AddSubgroup.mem_zmultiples_iff]
      let q : ℕ := w * (d / m)
      have hn_gcd : (n : ℤ) = (q : ℤ) * Nat.gcdA q d + (d : ℤ) * Nat.gcdB q d := by
        have hbez := Nat.gcd_eq_gcd_ab q d
        have hn_eq : n = Nat.gcd q d := ht
        rw [hn_eq]
        exact hbez
      refine ⟨((d / m : ℕ) : ℤ) * Nat.gcdA q d, ?_⟩
      ext
      · change (((d / m : ℕ) : ℤ) * Nat.gcdA q d) • (m : ZMod d) = 0
        rw [zsmul_eq_mul]
        have hmul : (((d / m : ℕ) : ℤ) * Nat.gcdA q d) * (m : ℤ) = (d : ℤ) * Nat.gcdA q d := by
          have hdm : (m * (d / m) : ℕ) = d := Nat.mul_div_cancel' h.1
          have hdmZ : (m : ℤ) * ((d / m : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast hdm
          calc (((d / m : ℕ) : ℤ) * Nat.gcdA q d) * (m : ℤ)
              = ((m : ℤ) * ((d / m : ℕ) : ℤ)) * Nat.gcdA q d := by ring
            _ = (d : ℤ) * Nat.gcdA q d := by rw [hdmZ]
        have hcast : (((((d / m : ℕ) : ℤ) * Nat.gcdA q d) * (m : ℤ) : ℤ) : ZMod d) =
            (((d : ℤ) * Nat.gcdA q d : ℤ) : ZMod d) := congrArg Int.cast hmul
        simpa using hcast
      · change (((d / m : ℕ) : ℤ) * Nat.gcdA q d) • (w : ZMod d) = (n : ZMod d)
        rw [zsmul_eq_mul]
        have hmul : (((d / m : ℕ) : ℤ) * Nat.gcdA q d) * (w : ℤ) =
            (n : ℤ) - (d : ℤ) * Nat.gcdB q d := by
          have hqZ : (q : ℤ) = (w : ℤ) * ((d / m : ℕ) : ℤ) := by
            simp [q, Nat.cast_mul]
          rw [hqZ] at hn_gcd
          linarith
        have hcast : (((((d / m : ℕ) : ℤ) * Nat.gcdA q d) * (w : ℤ) : ℤ) : ZMod d) =
            (((n : ℤ) - (d : ℤ) * Nat.gcdB q d : ℤ) : ZMod d) := congrArg Int.cast hmul
        simpa using hcast
  · rw [AddSubgroup.zmultiples_le, hnfSubgroup_def]
    exact AddSubgroup.subset_closure (by simp)

/-- For Type 1 HNF parameters, the subgroup order equals $d / \gcd(m, w)$. -/
theorem card_hnfSubgroup_of_type1 {d m w n : ℕ} [NeZero d] (h : IsValidHNF d m w n)
    (ht : IsHNFType1 d m w n) :
    Nat.card (hnfSubgroup d m w n) = d / Nat.gcd m w := by
  have hd : 0 < d := (isValidHNF_pos h).1
  rw [card_hnfSubgroup h, ht, hnfThreshold]
  have hprod : m * Nat.gcd (w * (d / m)) d = d * Nat.gcd m w := by
    have hd_eq : d = m * (d / m) := (Nat.mul_div_cancel' h.1).symm
    have hgcd : Nat.gcd (w * (d / m)) d = Nat.gcd w m * (d / m) := by
      conv_lhs => rhs; rw [hd_eq]
      exact Nat.gcd_mul_right w (d / m) m
    rw [hgcd]
    calc m * (Nat.gcd w m * (d / m))
        = (m * (d / m)) * Nat.gcd w m := by ring
      _ = d * Nat.gcd m w := by rw [← hd_eq, Nat.gcd_comm]
  rw [hprod, sq, Nat.mul_div_mul_left d (Nat.gcd m w) hd]

/-- For Type 2 HNF parameters ($w = 0, n < d$), the subgroup splits as the direct product
$m\mathbb{Z}_d \times n\mathbb{Z}_d$. -/
theorem hnfSubgroup_eq_prod_of_type2 {d m w n : ℕ} (ht : IsHNFType2 d m w n) :
    hnfSubgroup d m w n =
      (AddSubgroup.zmultiples (m : ZMod d)).prod (AddSubgroup.zmultiples (n : ZMod d)) := by
  rcases ht with ⟨rfl, _⟩
  refine le_antisymm ?_ ?_
  · rw [hnfSubgroup_def, AddSubgroup.closure_le]
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, AddSubgroup.mem_prod]
      exact ⟨AddSubgroup.mem_zmultiples _, by simp⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_prod]
      exact ⟨by simp, AddSubgroup.mem_zmultiples _⟩
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp hxy
    rw [AddSubgroup.mem_zmultiples_iff] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have hdecomp : (a • (m : ZMod d), b • (n : ZMod d)) =
        a • ((m : ZMod d), (0 : ZMod d)) + b • ((0 : ZMod d), (n : ZMod d)) := by
      ext <;> simp
    rw [hdecomp, hnfSubgroup_def]
    exact add_mem
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) a)
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) b)

/-- Type 3 (non-split rank-2) HNF subgroups occur only in dimension $d \ge 4$. -/
theorem four_le_of_type3 {d m w n : ℕ} (h : IsValidHNF d m w n) (ht : IsHNFType3 d m w n) :
    4 ≤ d := by
  have hn_ge2 : 2 ≤ n := by
    have hw_pos : 0 < w := Nat.pos_of_ne_zero ht.1
    have hw_lt : w < n := h.2.2.1
    omega
  have hn_dvd_g : n ∣ hnfThreshold d m w := Nat.dvd_gcd h.2.2.2 h.2.1
  have hn_lt_g : n < hnfThreshold d m w := ht.2
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    simp [hnfThreshold] at hn_lt_g
  have hg_le_d : hnfThreshold d m w ≤ d := Nat.gcd_le_right _ hd_pos
  obtain ⟨k, hk⟩ := hn_dvd_g
  have hk_ge2 : 2 ≤ k := by
    by_contra hk_lt2
    interval_cases k
    · simp [hk] at hn_lt_g
    · simp [hk] at hn_lt_g
  calc 4 = 2 * 2 := by norm_num
    _ ≤ n * k := Nat.mul_le_mul hn_ge2 hk_ge2
    _ = hnfThreshold d m w := hk.symm
    _ ≤ d := hg_le_d

/-- Minimal Type 3 HNF witness in dimension $d = 4$ with $(m, w, n) = (1, 1, 2)$, generating
a non-split subgroup of order $8$. -/
theorem remark1_type3_witness :
    IsValidHNF 4 1 1 2 ∧ IsHNFType3 4 1 1 2 ∧ Nat.card (hnfSubgroup 4 1 1 2) = 8 := by
  have hvalid : IsValidHNF 4 1 1 2 := by
    refine ⟨⟨4, rfl⟩, ⟨2, rfl⟩, by decide, ?_⟩
    decide
  have htype : IsHNFType3 4 1 1 2 := by
    refine ⟨by decide, ?_⟩
    decide
  refine ⟨hvalid, htype, ?_⟩
  rw [card_hnfSubgroup hvalid]
  decide

/-! ### Section 3: Symplectic Inner Product and Symplectic Dual Subgroup -/

/-- Symplectic inner product $u \wedge v = u_2 v_1 - u_1 v_2 \in \mathbb{Z}_d$ on
`PhaseSpace d`. -/
def sympInner {d : ℕ} (u v : PhaseSpace d) : ZMod d :=
  u.2 * v.1 - u.1 * v.2

/-- Unfolding lemma for `sympInner`. -/
theorem sympInner_def {d : ℕ} (u v : PhaseSpace d) :
    sympInner u v = u.2 * v.1 - u.1 * v.2 := by rfl

/-- Evaluation of `sympInner` on explicit ordered pairs. -/
@[simp, grind =]
theorem sympInner_mk {d : ℕ} (i j k l : ZMod d) :
    sympInner (i, j) (k, l) = j * k - i * l := by rfl

/-- Left zero vanishing of `sympInner`. -/
theorem sympInner_zero_left {d : ℕ} (v : PhaseSpace d) :
    sympInner 0 v = 0 := by
  simp [sympInner]

/-- Right zero vanishing of `sympInner`. -/
theorem sympInner_zero_right {d : ℕ} (u : PhaseSpace d) :
    sympInner u 0 = 0 := by
  simp [sympInner]

/-- Alternating property `sympInner u u = 0`. -/
theorem sympInner_self {d : ℕ} (u : PhaseSpace d) :
    sympInner u u = 0 := by
  simp only [sympInner]
  ring

/-- Skew-symmetry `sympInner u v = -sympInner v u`. -/
theorem sympInner_skew {d : ℕ} (u v : PhaseSpace d) :
    sympInner u v = -sympInner v u := by
  simp only [sympInner]
  ring

/-- Left additivity of `sympInner`. -/
theorem sympInner_add_left {d : ℕ} (u₁ u₂ v : PhaseSpace d) :
    sympInner (u₁ + u₂) v = sympInner u₁ v + sympInner u₂ v := by
  simp only [sympInner, Prod.fst_add, Prod.snd_add]
  ring

/-- Right additivity of `sympInner`. -/
theorem sympInner_add_right {d : ℕ} (u v₁ v₂ : PhaseSpace d) :
    sympInner u (v₁ + v₂) = sympInner u v₁ + sympInner u v₂ := by
  simp only [sympInner, Prod.fst_add, Prod.snd_add]
  ring

/-- Left negation of `sympInner`. -/
theorem sympInner_neg_left {d : ℕ} (u v : PhaseSpace d) :
    sympInner (-u) v = -sympInner u v := by
  simp only [sympInner, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Right negation of `sympInner`. -/
theorem sympInner_neg_right {d : ℕ} (u v : PhaseSpace d) :
    sympInner u (-v) = -sympInner u v := by
  simp only [sympInner, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Left subtraction of `sympInner`. -/
theorem sympInner_sub_left {d : ℕ} (u₁ u₂ v : PhaseSpace d) :
    sympInner (u₁ - u₂) v = sympInner u₁ v - sympInner u₂ v := by
  rw [sub_eq_add_neg, sympInner_add_left, sympInner_neg_left, ← sub_eq_add_neg]

/-- Right subtraction of `sympInner`. -/
theorem sympInner_sub_right {d : ℕ} (u v₁ v₂ : PhaseSpace d) :
    sympInner u (v₁ - v₂) = sympInner u v₁ - sympInner u v₂ := by
  rw [sub_eq_add_neg, sympInner_add_right, sympInner_neg_right, ← sub_eq_add_neg]

/-- Left natural-number scalar multiplication of `sympInner`. -/
theorem sympInner_nsmul_left {d : ℕ} (k : ℕ) (u v : PhaseSpace d) :
    sympInner (k • u) v = k • sympInner u v := by
  induction k with
  | zero => simp [sympInner_zero_left]
  | succ k ih => rw [succ_nsmul, sympInner_add_left, ih, succ_nsmul]

/-- Right natural-number scalar multiplication of `sympInner`. -/
theorem sympInner_nsmul_right {d : ℕ} (k : ℕ) (u v : PhaseSpace d) :
    sympInner u (k • v) = k • sympInner u v := by
  induction k with
  | zero => simp [sympInner_zero_right]
  | succ k ih => rw [succ_nsmul, sympInner_add_right, ih, succ_nsmul]

/-- Left integer scalar multiplication of `sympInner`. -/
theorem sympInner_zsmul_left {d : ℕ} (k : ℤ) (u v : PhaseSpace d) :
    sympInner (k • u) v = k • sympInner u v := by
  rcases k with k | k
  · simpa using sympInner_nsmul_left k u v
  · rw [negSucc_zsmul, sympInner_neg_left, sympInner_nsmul_left, negSucc_zsmul]

/-- Right integer scalar multiplication of `sympInner`. -/
theorem sympInner_zsmul_right {d : ℕ} (k : ℤ) (u v : PhaseSpace d) :
    sympInner u (k • v) = k • sympInner u v := by
  rcases k with k | k
  · simpa using sympInner_nsmul_right k u v
  · rw [negSucc_zsmul, sympInner_neg_right, sympInner_nsmul_right, negSucc_zsmul]

/-- Nondegeneracy of the symplectic inner product on `PhaseSpace d`. -/
theorem sympInner_nondegenerate {d : ℕ} {u : PhaseSpace d}
    (h : ∀ v : PhaseSpace d, sympInner u v = 0) : u = 0 := by
  have h1 : u.2 = 0 := by simpa [sympInner] using h (1, 0)
  have h2 : u.1 = 0 := by
    have := h (0, 1)
    simp only [sympInner, mul_zero, zero_sub, neg_eq_zero, mul_one] at this
    exact this
  exact Prod.ext h2 h1

/-- Symplectic dual subgroup $G^\perp = \{v \in \mathbb{Z}_d \times \mathbb{Z}_d \mid
\forall u \in G,\; u \wedge v = 0\}$. -/
def sympDual {d : ℕ} (G : AddSubgroup (PhaseSpace d)) : AddSubgroup (PhaseSpace d) where
  carrier := {v : PhaseSpace d | ∀ u ∈ G, sympInner u v = 0}
  zero_mem' u _ := sympInner_zero_right u
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    rw [sympInner_add_right, hv₁ u hu, hv₂ u hu, add_zero]
  neg_mem' {v} hv u hu := by
    rw [sympInner_neg_right, hv u hu, neg_zero]

/-- Membership characterization for `sympDual G`. -/
@[simp, grind =]
theorem mem_sympDual {d : ℕ} {G : AddSubgroup (PhaseSpace d)} {v : PhaseSpace d} :
    v ∈ sympDual G ↔ ∀ u ∈ G, sympInner u v = 0 := by rfl

private lemma sum_rootOfUnity_mul {d : ℕ} [NeZero d] (a : ZMod d) :
    ∑ x : ZMod d, WeylHeisenberg.rootOfUnity (a * x) = if a = 0 then (d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · rw [ite_eq_right ha]
    let S : ℂ := ∑ x : ZMod d, WeylHeisenberg.rootOfUnity (a * x)
    have hshift : WeylHeisenberg.rootOfUnity a * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod d,
          WeylHeisenberg.rootOfUnity a * WeylHeisenberg.rootOfUnity (a * x) =
            WeylHeisenberg.rootOfUnity (a * (x + 1)) := by
        intro x
        rw [← WeylHeisenberg.rootOfUnity_add, mul_add, mul_one, add_comm]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ (fun _ ↦ rfl)
    have hmul : (WeylHeisenberg.rootOfUnity a - 1) * S = 0 := by
      linear_combination hshift
    have hne : WeylHeisenberg.rootOfUnity a - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff a).mp ha)
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Full phase-space character orthogonality for `WeylHeisenberg.rootOfUnity ∘ sympInner u`. -/
theorem sum_rootOfUnity_sympInner_univ {d : ℕ} [NeZero d] (u : PhaseSpace d) :
    ∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (sympInner u v) =
      if u = 0 then (d : ℂ) ^ 2 else 0 := by
  have hfactor : ∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (sympInner u v) =
      (∑ k : ZMod d, WeylHeisenberg.rootOfUnity (u.2 * k)) *
        (∑ l : ZMod d, WeylHeisenberg.rootOfUnity ((-u.1) * l)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sympInner_def, sub_eq_add_neg, neg_mul, WeylHeisenberg.rootOfUnity_add]
  rw [hfactor, sum_rootOfUnity_mul, sum_rootOfUnity_mul]
  by_cases hu : u = 0
  · subst hu
    simp [sq]
  · rw [ite_eq_right hu]
    have hnot : ¬ (u.2 = 0 ∧ -u.1 = 0) := by
      rintro ⟨h2, h1⟩
      exact hu (Prod.ext (neg_eq_zero.mp h1) h2)
    by_cases h2 : u.2 = 0
    · have h1 : -u.1 ≠ 0 := fun h1 ↦ hnot ⟨h2, h1⟩
      simp [h2, h1]
    · simp [h2]

/-- Subgroup character sum over `v ∈ sympDual G` equals `Nat.card G`. -/
theorem sum_rootOfUnity_sympInner_subgroup_of_mem {d : ℕ}
    (G : AddSubgroup (PhaseSpace d)) [Fintype G] {v : PhaseSpace d} (hv : v ∈ sympDual G) :
    ∑ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v) = (Nat.card G : ℂ) := by
  have hterm : ∀ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v) = 1 := fun u ↦ by
    rw [hv u.1 u.2, WeylHeisenberg.rootOfUnity_zero]
  simp_rw [hterm]
  simp [Nat.card_eq_fintype_card]

/-- Subgroup character sum vanishes outside `sympDual G`. -/
theorem sum_rootOfUnity_sympInner_subgroup_of_not_mem {d : ℕ} [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) [Fintype G] {v : PhaseSpace d} (hv : v ∉ sympDual G) :
    ∑ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v) = 0 := by
  rw [mem_sympDual] at hv
  push Not at hv
  obtain ⟨u₀, hu₀, hne0⟩ := hv
  let g : G := ⟨u₀, hu₀⟩
  let S : ℂ := ∑ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v)
  have hshift : WeylHeisenberg.rootOfUnity (sympInner u₀ v) * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have hterm : ∀ u : G,
        WeylHeisenberg.rootOfUnity (sympInner u₀ v) *
          WeylHeisenberg.rootOfUnity (sympInner u.1 v) =
          WeylHeisenberg.rootOfUnity (sympInner (g + u).1 v) := by
      intro u
      rw [← WeylHeisenberg.rootOfUnity_add, AddSubgroup.coe_add, sympInner_add_left]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun _ ↦ rfl)
  have hmul : (WeylHeisenberg.rootOfUnity (sympInner u₀ v) - 1) * S = 0 := by
    linear_combination hshift
  have hne : WeylHeisenberg.rootOfUnity (sympInner u₀ v) - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff (sympInner u₀ v)).mp hne0)
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Subgroup character orthogonality for `WeylHeisenberg.rootOfUnity ∘ sympInner · v`. -/
theorem sum_rootOfUnity_sympInner_subgroup {d : ℕ} [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) [Fintype G] (v : PhaseSpace d)
    [Decidable (v ∈ sympDual G)] :
    ∑ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v) =
      if v ∈ sympDual G then (Nat.card G : ℂ) else 0 := by
  split_ifs with hv
  · exact sum_rootOfUnity_sympInner_subgroup_of_mem G hv
  · exact sum_rootOfUnity_sympInner_subgroup_of_not_mem G hv

/-- Cardinality duality `Nat.card G * Nat.card (sympDual G) = d ^ 2`. -/
theorem card_mul_card_sympDual {d : ℕ} [NeZero d] (G : AddSubgroup (PhaseSpace d)) :
    Nat.card G * Nat.card (sympDual G) = d ^ 2 := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (sympDual G)
  have h1 : ∑ v : PhaseSpace d, ∑ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v) =
      ((Nat.card G * Nat.card (sympDual G) : ℕ) : ℂ) := by
    simp_rw [sum_rootOfUnity_sympInner_subgroup G]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun v : PhaseSpace d ↦ v ∈ sympDual G)).card =
        Nat.card (sympDual G) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, Nat.cast_mul, mul_comm]
  have h2 : ∑ v : PhaseSpace d, ∑ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v) =
      ((d ^ 2 : ℕ) : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [sum_rootOfUnity_sympInner_univ]
    have hzero : ∀ u : G, (u.1 = 0) ↔ (u = 0) := fun u ↦ by
      rw [Subtype.ext_iff, AddSubgroup.coe_zero]
    have hite : ∀ u : G, (if u.1 = 0 then (d : ℂ) ^ 2 else 0) =
        if u = 0 then (d : ℂ) ^ 2 else 0 := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · have hu1 : u.1 ≠ 0 := mt (hzero u).mp hu
        simp [hu, hu1]
    simp_rw [hite]
    simp
  exact Nat.cast_injective (h1.symm.trans h2)

/-- Double symplectic dual containment `G ≤ sympDual (sympDual G)`. -/
theorem le_sympDual_sympDual {d : ℕ} (G : AddSubgroup (PhaseSpace d)) :
    G ≤ sympDual (sympDual G) := by
  intro u hu v hv
  rw [sympInner_skew, hv u hu, neg_zero]

/-- Double symplectic dual involution `sympDual (sympDual G) = G`. -/
theorem sympDual_sympDual {d : ℕ} [NeZero d] (G : AddSubgroup (PhaseSpace d)) :
    sympDual (sympDual G) = G := by
  have hle : G ≤ sympDual (sympDual G) := le_sympDual_sympDual G
  have hcard1 := card_mul_card_sympDual G
  have hcard2 := card_mul_card_sympDual (sympDual G)
  have hpos : 0 < Nat.card (sympDual G) := Nat.card_pos
  have hcard_eq : Nat.card (sympDual (sympDual G)) = Nat.card G :=
    Nat.eq_of_mul_eq_mul_left hpos (by linarith [mul_comm (Nat.card G) (Nat.card (sympDual G))])
  exact (AddSubgroup.eq_of_le_of_card_ge hle hcard_eq.le).symm

/-- Antitonicity of `sympDual`: if `G₁ ≤ G₂`, then `sympDual G₂ ≤ sympDual G₁`. -/
theorem sympDual_anti {d : ℕ} {G₁ G₂ : AddSubgroup (PhaseSpace d)} (h : G₁ ≤ G₂) :
    sympDual G₂ ≤ sympDual G₁ :=
  fun _ hv u hu ↦ hv u (h hu)

/-- Symplectic dual of a join equals the meet of symplectic duals:
`sympDual (G₁ ⊔ G₂) = sympDual G₁ ⊓ sympDual G₂`. -/
theorem sympDual_sup {d : ℕ} (G₁ G₂ : AddSubgroup (PhaseSpace d)) :
    sympDual (G₁ ⊔ G₂) = sympDual G₁ ⊓ sympDual G₂ := by
  refine le_antisymm ?_ ?_
  · exact le_inf (sympDual_anti le_sup_left) (sympDual_anti le_sup_right)
  · rintro v ⟨hv₁, hv₂⟩
    have hle : G₁ ⊔ G₂ ≤ sympDual (AddSubgroup.zmultiples v) := by
      refine sup_le ?_ ?_
      · intro u hu z hz
        rw [AddSubgroup.mem_zmultiples_iff] at hz
        obtain ⟨k, rfl⟩ := hz
        rw [sympInner_zsmul_left, sympInner_skew v u, hv₁ u hu, neg_zero, zsmul_zero]
      · intro u hu z hz
        rw [AddSubgroup.mem_zmultiples_iff] at hz
        obtain ⟨k, rfl⟩ := hz
        rw [sympInner_zsmul_left, sympInner_skew v u, hv₂ u hu, neg_zero, zsmul_zero]
    intro u hu
    rw [sympInner_skew]
    exact neg_eq_zero.mpr (hle hu v (AddSubgroup.mem_zmultiples v))

/-- Symplectic dual of the trivial subgroup is the full phase space. -/
@[simp]
theorem sympDual_bot {d : ℕ} :
    sympDual (⊥ : AddSubgroup (PhaseSpace d)) = ⊤ := by
  ext v
  simp [sympInner_zero_left]

/-- Symplectic dual of the full phase space is the trivial subgroup. -/
@[simp]
theorem sympDual_top {d : ℕ} :
    sympDual (⊤ : AddSubgroup (PhaseSpace d)) = ⊥ := by
  ext v
  simp only [mem_sympDual, AddSubgroup.mem_top, forall_true_left, AddSubgroup.mem_bot]
  refine ⟨fun h ↦ sympInner_nondegenerate fun u ↦ ?_, fun h u ↦ by rw [h, sympInner_zero_right]⟩
  rw [sympInner_skew, h u, neg_zero]

/-- Symplectic dual of a meet equals the join of symplectic duals:
`sympDual (G₁ ⊓ G₂) = sympDual G₁ ⊔ sympDual G₂`. -/
theorem sympDual_inf {d : ℕ} [NeZero d] (G₁ G₂ : AddSubgroup (PhaseSpace d)) :
    sympDual (G₁ ⊓ G₂) = sympDual G₁ ⊔ sympDual G₂ := by
  rw [← sympDual_sympDual (sympDual G₁ ⊔ sympDual G₂), sympDual_sup,
    sympDual_sympDual, sympDual_sympDual]

/-! ### Section 4: Subgroup Counting and Maximality -/

/-- Set of valid diagonal HNF parameter pairs $\mathcal{S}_K = \{(m, n) \mid m \mid d,\;
n \mid d,\; m n K = d^2\}$. -/
def hnfDiagSet (d K : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.divisors d ×ˢ Nat.divisors d).filter fun mn ↦ mn.1 * mn.2 * K = d ^ 2

/-- Unfolding lemma for `hnfDiagSet`. -/
theorem hnfDiagSet_def (d K : ℕ) :
    hnfDiagSet d K =
      (Nat.divisors d ×ˢ Nat.divisors d).filter fun mn ↦ mn.1 * mn.2 * K = d ^ 2 := by rfl

/-- Membership characterization for `hnfDiagSet d K`. -/
@[simp, grind =]
theorem mem_hnfDiagSet {d K : ℕ} {mn : ℕ × ℕ} :
    mn ∈ hnfDiagSet d K ↔
      mn.1 ∈ Nat.divisors d ∧ mn.2 ∈ Nat.divisors d ∧ mn.1 * mn.2 * K = d ^ 2 := by
  rw [hnfDiagSet_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- At $K = d$ with $d \neq 0$, `hnfDiagSet d d` consists of pairs $(m, n)$ with $m n = d$. -/
theorem mem_hnfDiagSet_self {d : ℕ} [NeZero d] {mn : ℕ × ℕ} :
    mn ∈ hnfDiagSet d d ↔ mn.1 * mn.2 = d := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  rw [mem_hnfDiagSet]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : mn.1 * mn.2 * d = d * d := by simpa [sq] using h.2.2
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  · refine ⟨Nat.mem_divisors.mpr ⟨⟨mn.2, h.symm⟩, hd0⟩,
      Nat.mem_divisors.mpr ⟨⟨mn.1, by rw [mul_comm, h]⟩, hd0⟩, ?_⟩
    rw [h, sq]

/-- Total number of additive subgroups of `PhaseSpace d` of cardinality `K`. -/
noncomputable def subgroupCount (d K : ℕ) : ℕ :=
  {G : AddSubgroup (PhaseSpace d) | Nat.card G = K}.ncard

/-- Unfolding lemma for `subgroupCount`. -/
theorem subgroupCount_def (d K : ℕ) :
    subgroupCount d K = {G : AddSubgroup (PhaseSpace d) | Nat.card G = K}.ncard := by rfl

private lemma card_filter_dvd_mul_eq_gcd {n q : ℕ} (hn : 0 < n) :
    ((Finset.range n).filter fun w ↦ n ∣ w * q).card = Nat.gcd n q := by
  let g : ℕ := Nat.gcd n q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hn
  let n' : ℕ := n / g
  let q' : ℕ := q / g
  have hn_eq : n = n' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n q)).symm
  have hq_eq : q = q' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n q)).symm
  have hn' : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n q)) hg
  have hcop : Nat.Coprime n' q' := Nat.coprime_div_gcd_div_gcd hg
  have hdvd_iff : ∀ w : ℕ, (n ∣ w * q) ↔ n' ∣ w := by
    intro w
    have hmul : w * q = (w * q') * g := by
      conv_lhs => rw [hq_eq]
      ring
    rw [hn_eq, hmul, Nat.mul_dvd_mul_iff_right hg]
    exact ⟨hcop.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h q'⟩
  have hset : ((Finset.range n).filter fun w ↦ n ∣ w * q) =
      (Finset.range g).image (fun k ↦ n' * k) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hdvd_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hw, k, rfl⟩
      rw [hn_eq] at hw
      exact ⟨k, Nat.lt_of_mul_lt_mul_left hw, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hn_eq ▸ Nat.mul_lt_mul_of_pos_left hk hn', ⟨k, rfl⟩⟩
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ hn'.ne'), Finset.card_range]

private def hnfTripleSet (d K : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (hnfDiagSet d K).biUnion fun mn ↦
    ((Finset.range mn.2).filter fun w ↦ mn.2 ∣ w * (d / mn.1)).image fun w ↦
      (mn.1, w, mn.2)

private lemma mem_hnfTripleSet_iff {d K : ℕ} [NeZero d] {p : ℕ × ℕ × ℕ} :
    p ∈ hnfTripleSet d K ↔ IsValidHNF d p.1 p.2.1 p.2.2 ∧ p.1 * p.2.2 * K = d ^ 2 := by
  have hd0 : d ≠ 0 := NeZero.ne d
  rcases p with ⟨m, w, n⟩
  simp only [hnfTripleSet, Finset.mem_biUnion, mem_hnfDiagSet, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, IsValidHNF]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨m', n'⟩, ⟨hm', hn', hprod⟩, w', ⟨hw', hdvd⟩, heq⟩
    have hm_eq : m' = m := congrArg Prod.fst heq
    have hw_eq : w' = w := congrArg (fun q : ℕ × ℕ × ℕ ↦ q.2.1) heq
    have hn_eq : n' = n := congrArg (fun q : ℕ × ℕ × ℕ ↦ q.2.2) heq
    subst hm_eq hw_eq hn_eq
    exact ⟨⟨(Nat.mem_divisors.mp hm').1, (Nat.mem_divisors.mp hn').1, hw', hdvd⟩, hprod⟩
  · rintro ⟨⟨hm, hn, hw, hdvd⟩, hprod⟩
    exact ⟨(m, n), ⟨Nat.mem_divisors.mpr ⟨hm, hd0⟩, Nat.mem_divisors.mpr ⟨hn, hd0⟩, hprod⟩,
      w, ⟨hw, hdvd⟩, rfl⟩

private lemma card_hnfTripleSet {d K : ℕ} :
    (hnfTripleSet d K).card = ∑ mn ∈ hnfDiagSet d K, Nat.gcd mn.2 (d / mn.1) := by
  rw [hnfTripleSet, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun mn hmn ↦ ?_
    rw [Finset.card_image_of_injective]
    · have hn_pos : 0 < mn.2 := Nat.pos_of_mem_divisors (mem_hnfDiagSet.mp hmn).2.1
      exact card_filter_dvd_mul_eq_gcd hn_pos
    · intro w₁ w₂ heq
      exact congrArg (fun q : ℕ × ℕ × ℕ ↦ q.2.1) heq
  · intro mn₁ _ mn₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    obtain ⟨w₁, _, rfl⟩ := hp₁
    obtain ⟨w₂, _, heq⟩ := hp₂
    exact hne (Prod.ext (congrArg (fun q : ℕ × ℕ × ℕ ↦ q.1) heq.symm)
      (congrArg (fun q : ℕ × ℕ × ℕ ↦ q.2.2) heq.symm))

/-- Exact count of subgroups of `PhaseSpace d` of order $K$ ($1 \le K$, $K \mid d^2$) as a sum
of greatest common divisors over $\mathcal{S}_K$. -/
theorem subgroupCount_eq_sum_gcd {d K : ℕ} [NeZero d] (hK1 : 1 ≤ K) (hKd : K ∣ d ^ 2) :
    subgroupCount d K = ∑ mn ∈ hnfDiagSet d K, Nat.gcd mn.2 (d / mn.1) := by
  have hdiv : ∀ m n : ℕ, m * n * K = d ^ 2 ↔ m * n = d ^ 2 / K := fun m n ↦ by
    conv_lhs => rhs; rw [← Nat.div_mul_cancel hKd]
    exact ⟨Nat.eq_of_mul_eq_mul_right hK1, fun h ↦ by rw [h]⟩
  let φ : ℕ × ℕ × ℕ → AddSubgroup (PhaseSpace d) := fun p ↦ hnfSubgroup d p.1 p.2.1 p.2.2
  have hinj : Set.InjOn φ (hnfTripleSet d K : Set (ℕ × ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (mem_hnfTripleSet_iff.mp hp₁).1
    have h2 := (mem_hnfTripleSet_iff.mp hp₂).1
    exact (existsUnique_hnf (φ p₁)).unique ⟨h1, rfl⟩ ⟨h2, heq.symm⟩
  have himg : φ '' (hnfTripleSet d K : Set (ℕ × ℕ × ℕ)) =
      {G : AddSubgroup (PhaseSpace d) | Nat.card G = K} := by
    ext G
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hvalid, hprod⟩ := mem_hnfTripleSet_iff.mp hp
      have hcard := card_hnfSubgroup_mul hvalid
      have hmn_eq : p.1 * p.2.2 = d ^ 2 / K := (hdiv p.1 p.2.2).mp hprod
      rw [hmn_eq] at hcard
      exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd (sq_pos_of_pos
        (isValidHNF_pos hvalid).1) hKd) hK1) (hcard.trans (Nat.mul_div_cancel' hKd).symm)
    · intro hG
      obtain ⟨p, ⟨hvalid, hp_eq⟩, _⟩ := existsUnique_hnf G
      refine ⟨p, mem_hnfTripleSet_iff.mpr ⟨hvalid, (hdiv p.1 p.2.2).mpr ?_⟩, hp_eq⟩
      have hcard := card_hnfSubgroup_mul hvalid
      rw [hp_eq, hG] at hcard
      exact Nat.eq_div_of_mul_eq_right (Nat.succ_le_iff.mp hK1).ne'
        (by linarith [mul_comm K (p.1 * p.2.2)])
  rw [subgroupCount_def, ← himg, hinj.ncard_image, Set.ncard_coe_finset, card_hnfTripleSet]

/-- At $K = d$, the subgroup count equals $\sum_{m \mid d} (d / m)$. -/
theorem subgroupCount_self_eq_sum_div (d : ℕ) [NeZero d] :
    subgroupCount d d = ∑ m ∈ Nat.divisors d, d / m := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  rw [subgroupCount_eq_sum_gcd (Nat.one_le_iff_ne_zero.mpr hd0) (dvd_pow_self d two_ne_zero)]
  symm
  refine Finset.sum_bij (fun m _ ↦ (m, d / m)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_hnfDiagSet_self]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
  · intro m₁ _ m₂ _ heq
    exact congrArg Prod.fst heq
  · intro mn hmn
    have hmul : mn.1 * mn.2 = d := mem_hnfDiagSet_self.mp hmn
    have hm_dvd : mn.1 ∣ d := ⟨mn.2, hmul.symm⟩
    have hm_pos : 0 < mn.1 := Nat.pos_of_dvd_of_pos hm_dvd hd_pos
    refine ⟨mn.1, Nat.mem_divisors.mpr ⟨hm_dvd, hd0⟩, Prod.ext rfl ?_⟩
    exact (Nat.eq_div_of_mul_eq_right hm_pos.ne' hmul).symm
  · intro m _
    exact (Nat.gcd_self (d / m)).symm

/-- At $K = d$, the subgroup count equals the divisor sum $\sigma_1(d)$. -/
theorem subgroupCount_self_eq_sigma (d : ℕ) [NeZero d] :
    subgroupCount d d = ArithmeticFunction.sigma 1 d := by
  rw [subgroupCount_self_eq_sum_div, ArithmeticFunction.sigma_eq_sum_div 1 d]
  simp only [pow_one]

/-- Prime-factorization product formula for `subgroupCount d d`. -/
theorem subgroupCount_self_eq_prod_primeFactors (d : ℕ) [NeZero d] :
    subgroupCount d d =
      ∏ p ∈ d.primeFactors, (p ^ (d.factorization p + 1) - 1) / (p - 1) := by
  rw [subgroupCount_self_eq_sigma, Nat.sigma_one_eq_prod_primeFactors (NeZero.ne d)]
  exact Finset.prod_congr rfl fun p hp ↦
    Nat.sigma_one_prime_pow_eq_div (Nat.prime_of_mem_primeFactors hp) _

/-- Maximality at $K = d$: the number of subgroups of order $K$ never exceeds the number of
subgroups of order $d$. -/
theorem subgroupCount_le_subgroupCount_self (d K : ℕ) [NeZero d] :
    subgroupCount d K ≤ subgroupCount d d := by
  by_cases hK : 1 ≤ K ∧ K ∣ d ^ 2
  · rw [subgroupCount_eq_sum_gcd hK.1 hK.2, subgroupCount_self_eq_sigma,
      ArithmeticFunction.sigma_one_apply]
    have hle_snd : ∑ mn ∈ hnfDiagSet d K, Nat.gcd mn.2 (d / mn.1) ≤
        ∑ mn ∈ hnfDiagSet d K, mn.2 := by
      refine Finset.sum_le_sum fun mn hmn ↦ ?_
      have hn_pos : 0 < mn.2 := Nat.pos_of_mem_divisors (mem_hnfDiagSet.mp hmn).2.1
      exact Nat.gcd_le_left (d / mn.1) hn_pos
    have hinj : Set.InjOn Prod.snd (hnfDiagSet d K : Set (ℕ × ℕ)) := by
      intro mn₁ hmn₁ mn₂ hmn₂ heq
      have h1 := mem_hnfDiagSet.mp hmn₁
      have h2 := mem_hnfDiagSet.mp hmn₂
      have hn_pos : 0 < mn₁.2 := Nat.pos_of_mem_divisors h1.2.1
      have hnk_pos : 0 < mn₁.2 * K := Nat.mul_pos hn_pos hK.1
      have hprod : mn₁.1 * (mn₁.2 * K) = mn₂.1 * (mn₁.2 * K) := by
        calc mn₁.1 * (mn₁.2 * K) = mn₁.1 * mn₁.2 * K := by ring
          _ = d ^ 2 := h1.2.2
          _ = mn₂.1 * mn₂.2 * K := h2.2.2.symm
          _ = mn₂.1 * (mn₁.2 * K) := by rw [heq]; ring
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hnk_pos hprod) heq
    have hsub : (hnfDiagSet d K).image Prod.snd ⊆ Nat.divisors d := by
      intro n hn
      obtain ⟨mn, hmn, rfl⟩ := Finset.mem_image.mp hn
      exact (mem_hnfDiagSet.mp hmn).2.1
    calc ∑ mn ∈ hnfDiagSet d K, Nat.gcd mn.2 (d / mn.1)
        ≤ ∑ mn ∈ hnfDiagSet d K, mn.2 := hle_snd
      _ = ∑ n ∈ (hnfDiagSet d K).image Prod.snd, n :=
          (Finset.sum_image (f := id) hinj).symm
      _ ≤ ∑ n ∈ Nat.divisors d, n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
  · have hemp : {G : AddSubgroup (PhaseSpace d) | Nat.card G = K} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hcard
      apply hK
      refine ⟨?_, ?_⟩
      · rw [← hcard]
        exact Nat.card_pos
      · obtain ⟨p, ⟨hvalid, hp_eq⟩, _⟩ := existsUnique_hnf G
        have hmul := card_hnfSubgroup_mul hvalid
        rw [hp_eq, hcard] at hmul
        exact ⟨p.1 * p.2.2, hmul.symm⟩
    rw [subgroupCount_def, hemp, Set.ncard_empty]
    exact Nat.zero_le _

end Papers.arxiv_2605_23852
