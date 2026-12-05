module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.Combinatorics.NoncrossingPartition.PerfectMatching
public import TauCeti.GroupTheory.Perm.SumCongr

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Pair-Partition Genus, Connected Two-Boundary Matchings, and Bridge Deletion

This module formalizes the topological genus of pair partitions (chord diagrams) and connected
two-boundary pair partitions:

- The genus $g(\pi) = \frac{n + 1 - c(\sigma_\pi \tau)}{2}$ of a pair partition
  $\pi \in \mathrm{Pair}(2n)$ (`pairGenus`), parity of $n + 1 - c(\sigma_\pi \tau)$, and the
  equivalence $g(\pi) = 0 \iff \pi \in \mathrm{NC}_2(2n)$ (`pairGenus_eq_zero_iff`).
- Single-point first-return invariance of `TauCeti.orbitCount` (`orbitCount_inducedPerm`).
- Exact Catalan count $\#\mathrm{Pair}_0(2n) = C_n$ (`card_pairGenus_zero_eq_catalan`) and bound
  $\#\mathrm{Pair}_0(2n) \le 4^n$ (`card_pairGenus_zero_le`).
- Connected two-boundary pair partitions (`IsConnectedBipartite`), two-boundary genus
  (`bipartiteGenus`), and bridge-chord deletion (`card_bipartiteGenus_le`).

## Main declarations

- `Papers.«arxiv-2608.02861».pairGenus`, `Papers.«arxiv-2608.02861».two_mul_pairGenus_add`,
  `Papers.«arxiv-2608.02861».pairGenus_eq_zero_iff`
- `Papers.«arxiv-2608.02861».inducedPerm`, `Papers.«arxiv-2608.02861».orbitCount_inducedPerm`
- `Papers.«arxiv-2608.02861».card_pairGenus_zero_eq_catalan`,
  `Papers.«arxiv-2608.02861».card_pairGenus_zero_le`
- `Papers.«arxiv-2608.02861».bipartiteCycle`, `Papers.«arxiv-2608.02861».IsConnectedBipartite`,
  `Papers.«arxiv-2608.02861».bipartiteGenus`, `Papers.«arxiv-2608.02861».card_bipartiteGenus_le`
-/

@[expose] public section

open Equiv Equiv.Perm Finset TauCeti

namespace Papers.arxiv_2608_02861

section PairGenusBasics

/-- Genus $g(\pi) = \frac{n + 1 - c(\sigma_\pi \tau)}{2}$ of a pair partition $\pi$ of
$\{0, \dots, 2n - 1\}$. -/
noncomputable def pairGenus {n : ℕ} (π : PerfectMatching (Fin (2 * n))) : ℕ :=
  (n + 1 - orbitCount (finRotate (2 * n) * π.val)) / 2

lemma pairGenus_def {n : ℕ} (π : PerfectMatching (Fin (2 * n))) :
    pairGenus π = (n + 1 - orbitCount (finRotate (2 * n) * π.val)) / 2 := rfl

@[simp]
theorem pairGenus_zero_size (π : PerfectMatching (Fin (2 * 0))) : pairGenus π = 0 := by
  simp [pairGenus]

/-- Cyclic-product symmetry $c(\sigma_\pi \tau) = c(\tau \sigma_\pi)$ in the genus formula
$g(\pi) = \frac{n + 1 - c(\sigma_\pi \tau)}{2}$. -/
theorem pairGenus_eq_of_mul_comm {n : ℕ} (π : PerfectMatching (Fin (2 * n))) :
    pairGenus π = (n + 1 - orbitCount (π.val * finRotate (2 * n))) / 2 := by
  rw [pairGenus_def, orbitCount_mul_comm]

private lemma neg_one_pow_eq_iff {a b : ℕ} :
    ((-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) ↔ a % 2 = b % 2 := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb]

/-- For $n \ge 1$, $2 \mid (n + 1 - c(\sigma_\pi \tau))$ and
$2 g(\pi) + c(\sigma_\pi \tau) = n + 1$. -/
theorem two_mul_pairGenus_add {n : ℕ} [NeZero n] (π : PerfectMatching (Fin (2 * n))) :
    2 * pairGenus π + orbitCount (finRotate (2 * n) * π.val) = n + 1 := by
  have hn : 2 * n ≠ 0 := by simp [NeZero.ne n]
  have hle : orbitCount (finRotate (2 * n) * π.val) ≤ n + 1 :=
    π.prop.orbitCount_finRotate_mul_le
  have hcard_le : orbitCount (finRotate (2 * n) * π.val) ≤ 2 * n :=
    (Perm.orbitCount_le_card _).trans_eq (by simp)
  have hsign_prod :
      Perm.sign (finRotate (2 * n) * π.val) =
        (-1 : ℤˣ) ^ (2 * n - orbitCount (finRotate (2 * n) * π.val)) := by
    simpa using Perm.sign_eq_neg_one_pow_card_sub_orbitCount (finRotate (2 * n) * π.val)
  have hsign_rot : Perm.sign (finRotate (2 * n)) = (-1 : ℤˣ) ^ (2 * n - 1) := by
    simp
  have hsign_pi : Perm.sign π.val = (-1 : ℤˣ) ^ n := by
    simpa using π.prop.sign_eq
  rw [Perm.sign_mul, hsign_rot, hsign_pi, ← pow_add] at hsign_prod
  have hmod : (2 * n - 1 + n) % 2 = (2 * n - orbitCount (finRotate (2 * n) * π.val)) % 2 :=
    neg_one_pow_eq_iff.mp hsign_prod
  have hdvd : 2 ∣ (n + 1 - orbitCount (finRotate (2 * n) * π.val)) := by
    omega
  rw [pairGenus_def, Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]

/-- A pair partition has genus $0$ if and only if it is noncrossing. -/
theorem pairGenus_eq_zero_iff {n : ℕ} (π : PerfectMatching (Fin (2 * n))) :
    pairGenus π = 0 ↔ π.val.IsNoncrossingMatching := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pairGenus_zero_size, true_iff]
    have h1 : π.val = 1 := Equiv.ext fun x ↦ Fin.elim0 x
    rw [h1]
    exact Equiv.Perm.isNoncrossingMatching_one
  · have : NeZero n := ⟨hn.ne'⟩
    have h2 := two_mul_pairGenus_add π
    have hnc := π.prop.orbitCount_finRotate_mul_eq_iff
    rw [← hnc]
    omega

end PairGenusBasics

section FirstReturnOrbitCount

/-- Induced first-return permutation on `{x : V // x ≠ u}` when `ρ u ≠ u`. -/
def inducedPerm {V : Type*} [DecidableEq V] (ρ : Perm V) {u : V} (hu : ρ u ≠ u) :
    Perm {x : V // x ≠ u} where
  toFun x := if h : ρ x.1 = u then ⟨ρ u, hu⟩ else ⟨ρ x.1, h⟩
  invFun y :=
    if h : ρ⁻¹ y.1 = u then ⟨ρ⁻¹ u, fun h' ↦ hu (by simpa using (congrArg ρ h').symm)⟩
    else ⟨ρ⁻¹ y.1, h⟩
  left_inv x := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact Subtype.ext (by simp [← h1])
    · exact False.elim (h2 (by simp))
    · exact False.elim (x.2 (by simpa using h2))
    · exact Subtype.ext (by simp)
  right_inv y := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact Subtype.ext (by simp [← h1])
    · exact False.elim (h2 (by simp))
    · exact False.elim (y.2 (by simpa using h2))
    · exact Subtype.ext (by simp)

@[simp]
theorem inducedPerm_apply_of_ne {V : Type*} [DecidableEq V] (ρ : Perm V) {u : V}
    (hu : ρ u ≠ u) {x : {x : V // x ≠ u}} (hx : ρ x.1 ≠ u) :
    (inducedPerm ρ hu x : V) = ρ x.1 := by
  simp [inducedPerm, hx]

@[simp]
theorem inducedPerm_apply_of_eq {V : Type*} [DecidableEq V] (ρ : Perm V) {u : V}
    (hu : ρ u ≠ u) {x : {x : V // x ≠ u}} (hx : ρ x.1 = u) :
    (inducedPerm ρ hu x : V) = ρ u := by
  simp [inducedPerm, hx]

/-- Removing a non-fixed point $u$ via its first-return map preserves `TauCeti.orbitCount`. -/
theorem orbitCount_inducedPerm {V : Type*} [Finite V] [DecidableEq V] (ρ : Perm V) {u : V}
    (hu : ρ u ≠ u) : orbitCount (inducedPerm ρ hu) = orbitCount ρ := by
  let σ := inducedPerm ρ hu
  let τ : Perm V := Perm.ofSubtype σ
  have hdecomp : ρ = swap u (ρ u) * τ := by
    ext x
    rw [Perm.mul_apply]
    by_cases hxu : x = u
    · subst hxu
      have hτu : τ x = x := Perm.ofSubtype_apply_of_not_mem σ (fun h ↦ h rfl)
      rw [hτu, swap_apply_left]
    · have hτx : τ x = (σ ⟨x, hxu⟩ : V) := Perm.ofSubtype_apply_of_mem σ hxu
      rw [hτx]
      by_cases hρx : ρ x = u
      · rw [inducedPerm_apply_of_eq ρ hu hρx, swap_apply_right, hρx]
      · rw [inducedPerm_apply_of_ne ρ hu hρx,
          swap_apply_of_ne_of_ne hρx (fun h ↦ hxu (ρ.injective h))]
  have hτu : τ u = u := Perm.ofSubtype_apply_of_not_mem σ (fun h ↦ h rfl)
  have hswap := orbitCount_mul_swap_add_one hτu hu
  rw [swap_comm (ρ u) u, orbitCount_mul_comm, ← hdecomp] at hswap
  let e : {x : V // x ≠ u} ⊕ Unit ≃ V :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ u)
      invFun := fun x ↦ if h : x = u then Sum.inr () else Sum.inl ⟨x, h⟩
      left_inv := fun z ↦ by
        rcases z with x | ⟨⟨⟩⟩
        · simp [x.2]
        · simp
      right_inv := fun x ↦ by
        by_cases h : x = u <;> simp [h] }
  have hconj : e.permCongr (Perm.sumCongr σ (1 : Perm Unit)) = τ := by
    ext x
    rw [permCongr_apply]
    by_cases h : x = u
    · subst h
      simp [e, hτu]
    · rw [Perm.ofSubtype_apply_of_mem σ h]
      simp [e, h]
  have horbτ : orbitCount τ = orbitCount (inducedPerm ρ hu) + 1 := by
    rw [← hconj, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, orbitCount_one]
    simp [σ]
  omega

end FirstReturnOrbitCount

section PlanarDyckBound

private def leftEndpointBool {m : ℕ} (π : PerfectMatching (Fin m)) : Fin m → Bool :=
  fun x ↦ decide (x < π.val x)

private lemma exists_adjacent_chord_of_isNoncrossing {m : ℕ} (hm : 0 < m)
    (π : PerfectMatching (Fin m)) (hnc : π.val.IsNoncrossingMatching) :
    ∃ a : Fin m, a < π.val a ∧ (π.val a : ℕ) = a.1 + 1 := by
  have hne1 : π.val ≠ 1 := fun h ↦ π.apply_ne ⟨0, hm⟩ (by simp [h])
  obtain ⟨a, ha, hin⟩ := hnc.exists_forall_apply_eq_self π.prop.involutive hne1
  refine ⟨a, ha, ?_⟩
  have hlt : a.1 < (π.val a).1 := ha
  by_contra hne
  have hmid : a.1 + 1 < (π.val a).1 := by omega
  let x : Fin m := ⟨a.1 + 1, by omega⟩
  have hx1 : a < x := Fin.lt_def.mpr (by simp [x])
  have hx2 : x < π.val a := Fin.lt_def.mpr (by simp [x, hmid])
  exact π.apply_ne x (hin x hx1 hx2)

private def skipAdjacentEmb {m : ℕ} (a : ℕ) (ha : a + 1 < m) : Fin (m - 2) ↪o Fin m where
  toFun i := ⟨if i.1 < a then i.1 else i.1 + 2, by split_ifs <;> omega⟩
  inj' i j hij := by
    ext
    simp only [Fin.ext_iff] at hij
    split_ifs at hij <;> omega
  map_rel_iff' {i j} := by
    change (if i.1 < a then i.1 else i.1 + 2) ≤ (if j.1 < a then j.1 else j.1 + 2) ↔ i.1 ≤ j.1
    split_ifs <;> omega

private lemma coe_skipAdjacentEmb {m : ℕ} (a : ℕ) (ha : a + 1 < m) (i : Fin (m - 2)) :
    (skipAdjacentEmb a ha i : ℕ) = if i.1 < a then i.1 else i.1 + 2 := rfl

private lemma range_skipAdjacentEmb {m : ℕ} (a : ℕ) (ha : a + 1 < m) (x : Fin m) :
    (x.1 ≠ a ∧ x.1 ≠ a + 1) ↔ ∃ i : Fin (m - 2), skipAdjacentEmb a ha i = x := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hlt : x.1 < a
    · refine ⟨⟨x.1, by omega⟩, Fin.ext ?_⟩
      rw [coe_skipAdjacentEmb]
      dsimp
      split_ifs
      omega
    · refine ⟨⟨x.1 - 2, by omega⟩, Fin.ext ?_⟩
      rw [coe_skipAdjacentEmb]
      dsimp
      split_ifs <;> omega
  · rintro ⟨i, rfl⟩
    rw [coe_skipAdjacentEmb]
    split_ifs <;> omega

private lemma leftEndpointBool_inj_of_isNoncrossing :
    ∀ (m : ℕ) (π₁ π₂ : PerfectMatching (Fin m)),
      π₁.val.IsNoncrossingMatching → π₂.val.IsNoncrossingMatching →
      leftEndpointBool π₁ = leftEndpointBool π₂ → π₁ = π₂
  | 0, π₁, π₂, _, _, _ => Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)
  | 1, π₁, _, _, _, _ =>
    False.elim (π₁.apply_ne 0 (Fin.ext (by omega)))
  | m + 2, π₁, π₂, hnc₁, hnc₂, heq => by
    obtain ⟨a, ha, hab_val⟩ := exists_adjacent_chord_of_isNoncrossing (by omega) π₁ hnc₁
    set b := π₁.val a
    have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hab_val
    have ha2_lt : a < π₂.val a := by
      have h1 : leftEndpointBool π₁ a = true := decide_eq_true ha
      rw [heq] at h1
      exact of_decide_eq_true h1
    have hb2_not_lt : ¬ (b < π₂.val b) := by
      have hb1 : π₁.val b = a := π₁.apply_apply a
      have h1 : leftEndpointBool π₁ b = false :=
        decide_eq_false (by rw [hb1]; exact not_lt_of_gt ha)
      rw [heq] at h1
      exact of_decide_eq_false h1
    have hπ₂a : π₂.val a = b := by
      by_contra hne
      have hgt : b < π₂.val a := by
        have h1 : a.1 < (π₂.val a).1 := ha2_lt
        have h2 : (π₂.val a).1 ≠ a.1 + 1 := fun h ↦ hne (Fin.ext (h.trans hab_val.symm))
        exact Fin.lt_def.mpr (by omega)
      have hle_b : (π₂.val b).1 ≤ a.1 + 1 := by
        have hle : π₂.val b ≤ b := not_lt.mp hb2_not_lt
        exact (Fin.le_def.mp hle).trans_eq hab_val
      have hne_b : (π₂.val b).1 ≠ a.1 + 1 := fun h ↦
        π₂.apply_ne b (Fin.ext (h.trans hab_val.symm))
      have hne_a : π₂.val b ≠ a := fun h ↦
        hne (π₂.apply_eq_of_apply_eq h)
      have hlt_a : π₂.val b < a :=
        Fin.lt_def.mpr (lt_of_le_of_ne (by omega) (fun h ↦ hne_a (Fin.ext h)))
      exact (Equiv.Perm.isNoncrossingMatching_iff.mp hnc₂) hlt_a
        (by rw [π₂.apply_apply]; exact ha) (by rw [π₂.apply_apply]; exact hgt)
    let emb := skipAdjacentEmb a.1 (by omega : a.1 + 1 < m + 2)
    have hpres : ∀ (π : PerfectMatching (Fin (m + 2))), π.val a = b →
        ∀ i : Fin m, ∃ j : Fin m, π.val (emb i) = emb j := by
      intro π hπa i
      have hne_ab : (emb i).1 ≠ a.1 ∧ (emb i).1 ≠ a.1 + 1 :=
        (range_skipAdjacentEmb a.1 (by omega) (emb i)).mpr ⟨i, rfl⟩
      have hne' : π.val (emb i) ≠ a ∧ π.val (emb i) ≠ b :=
        (π.apply_ne_and_ne_iff hπa (emb i)).mpr
          ⟨fun h ↦ hne_ab.1 (congrArg Fin.val h),
            fun h ↦ hne_ab.2 ((congrArg Fin.val h).trans hab_val)⟩
      obtain ⟨j, hj⟩ := (range_skipAdjacentEmb a.1 (by omega) (π.val (emb i))).mp
        ⟨fun h ↦ hne'.1 (Fin.ext h), fun h ↦ hne'.2 (Fin.ext (h.trans hab_val.symm))⟩
      exact ⟨j, hj.symm⟩
    let restrictSkip : ∀ (π : PerfectMatching (Fin (m + 2))), π.val a = b →
        PerfectMatching (Fin m) := fun π hπa ↦
      let f : Fin m → Fin m := fun i ↦ Classical.choose (hpres π hπa i)
      have hf : ∀ i, emb (f i) = π.val (emb i) := fun i ↦
        (Classical.choose_spec (hpres π hπa i)).symm
      PerfectMatching.ofInvolutive
        (fun i ↦ emb.injective (by change emb (f (f i)) = emb i; rw [hf, hf, π.apply_apply]))
        (fun i h ↦ π.apply_ne (emb i) (by change f i = i at h; rw [← hf, h]))
    let σ₁ := restrictSkip π₁ rfl
    let σ₂ := restrictSkip π₂ hπ₂a
    have hσ₁_semiconj : Function.Semiconj emb σ₁.val π₁.val := fun i ↦ by
      have h1 : σ₁.val i = Classical.choose (hpres π₁ rfl i) :=
        PerfectMatching.ofInvolutive_apply _ _ i
      rw [h1]
      exact (Classical.choose_spec (hpres π₁ rfl i)).symm
    have hσ₂_semiconj : Function.Semiconj emb σ₂.val π₂.val := fun i ↦ by
      have h2 : σ₂.val i = Classical.choose (hpres π₂ hπ₂a i) :=
        PerfectMatching.ofInvolutive_apply _ _ i
      rw [h2]
      exact (Classical.choose_spec (hpres π₂ hπ₂a i)).symm
    have hσ_eq : σ₁ = σ₂ := by
      refine leftEndpointBool_inj_of_isNoncrossing m σ₁ σ₂
        (hnc₁.of_semiconj emb.strictMono hσ₁_semiconj)
        (hnc₂.of_semiconj emb.strictMono hσ₂_semiconj) ?_
      ext i
      simp only [leftEndpointBool, ← emb.strictMono.lt_iff_lt, hσ₁_semiconj i, hσ₂_semiconj i]
      exact congrFun heq (emb i)
    refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    by_cases hx : x.1 ≠ a.1 ∧ x.1 ≠ a.1 + 1
    · obtain ⟨i, rfl⟩ := (range_skipAdjacentEmb a.1 (by omega) x).mp hx
      have h1 := hσ₁_semiconj i
      have h2 := hσ₂_semiconj i
      rw [hσ_eq] at h1
      exact h1.symm.trans h2
    · have hx' : x = a ∨ x = b := by
        rcases eq_or_ne x.1 a.1 with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by omega))
      rcases hx' with rfl | rfl
      · exact hπ₂a.symm
      · have hb1 : π₁.val b = a := π₁.apply_apply a
        have hb2 : π₂.val b = a := π₂.apply_eq_of_apply_eq hπ₂a
        rw [hb1, hb2]

/-- The number of genus-$0$ (noncrossing) pair partitions of $2n$ points equals `catalan n`. -/
theorem card_pairGenus_zero_eq_catalan (n : ℕ) :
    Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = 0} = catalan n := by
  have e : {π : PerfectMatching (Fin (2 * n)) // pairGenus π = 0} ≃
      {π : PerfectMatching (Fin (2 * n)) // π.val.IsNoncrossingMatching} :=
    Equiv.subtypeEquivRight fun π ↦ pairGenus_eq_zero_iff π
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card]
  exact TauCeti.PerfectMatching.card_isNoncrossingMatching_eq_catalan (Fintype.card_fin (2 * n))

/-- The number of genus-$0$ (noncrossing) pair partitions of $2n$ points is at most $4^n$. -/
theorem card_pairGenus_zero_le (n : ℕ) :
    Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = 0} ≤ 4 ^ n := by
  have hinj : Function.Injective
      (fun π : {π : PerfectMatching (Fin (2 * n)) // pairGenus π = 0} ↦
        leftEndpointBool π.1) := by
    intro π₁ π₂ h
    exact Subtype.ext (leftEndpointBool_inj_of_isNoncrossing (2 * n) π₁.1 π₂.1
      ((pairGenus_eq_zero_iff π₁.1).mp π₁.2) ((pairGenus_eq_zero_iff π₂.1).mp π₂.2) h)
  calc Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = 0}
      ≤ Fintype.card (Fin (2 * n) → Bool) := Fintype.card_le_of_injective _ hinj
    _ = 2 ^ (2 * n) := by simp
    _ = 4 ^ n := by rw [pow_mul]; norm_num

end PlanarDyckBound

section ConnectedTwoBoundaryAndBridgeDeletion

/-- Two-boundary cycle permutation
$\tau_{m_1, m_2} = \mathrm{finRotate}(m_1) \oplus \mathrm{finRotate}(m_2)$ on `Fin m₁ ⊕ Fin m₂`. -/
def bipartiteCycle (m₁ m₂ : ℕ) : Perm (Fin m₁ ⊕ Fin m₂) :=
  Perm.sumCongr (finRotate m₁) (finRotate m₂)

theorem bipartiteCycle_def (m₁ m₂ : ℕ) :
    bipartiteCycle m₁ m₂ = Perm.sumCongr (finRotate m₁) (finRotate m₂) := rfl

@[simp]
theorem bipartiteCycle_inl (m₁ m₂ : ℕ) (i : Fin m₁) :
    bipartiteCycle m₁ m₂ (Sum.inl i) = Sum.inl (finRotate m₁ i) := rfl

@[simp]
theorem bipartiteCycle_inr (m₁ m₂ : ℕ) (j : Fin m₂) :
    bipartiteCycle m₁ m₂ (Sum.inr j) = Sum.inr (finRotate m₂ j) := rfl

/-- A pair partition $\pi$ of `Fin m₁ ⊕ Fin m₂` is connected between the two boundaries when it
contains at least one bridge chord joining `Fin m₁` and `Fin m₂`. -/
def IsConnectedBipartite {m₁ m₂ : ℕ} (π : PerfectMatching (Fin m₁ ⊕ Fin m₂)) : Prop :=
  ∃ i : Fin m₁, ∃ j : Fin m₂, π.val (Sum.inl i) = Sum.inr j

theorem isConnectedBipartite_iff {m₁ m₂ : ℕ} (π : PerfectMatching (Fin m₁ ⊕ Fin m₂)) :
    IsConnectedBipartite π ↔ ∃ i : Fin m₁, ∃ j : Fin m₂, π.val (Sum.inl i) = Sum.inr j :=
  Iff.rfl

instance instDecidableIsConnectedBipartite {m₁ m₂ : ℕ}
    (π : PerfectMatching (Fin m₁ ⊕ Fin m₂)) : Decidable (IsConnectedBipartite π) :=
  Fintype.decidableExistsFintype

/-- Two-boundary genus $h(\pi) = \frac{(m_1 + m_2)/2 - c(\sigma_\pi \tau_{m_1, m_2})}{2}$
of a connected two-boundary pair partition. -/
noncomputable def bipartiteGenus {m₁ m₂ : ℕ} (π : PerfectMatching (Fin m₁ ⊕ Fin m₂)) : ℕ :=
  ((m₁ + m₂) / 2 - orbitCount (bipartiteCycle m₁ m₂ * π.val)) / 2

lemma bipartiteGenus_def {m₁ m₂ : ℕ} (π : PerfectMatching (Fin m₁ ⊕ Fin m₂)) :
    bipartiteGenus π = ((m₁ + m₂) / 2 - orbitCount (bipartiteCycle m₁ m₂ * π.val)) / 2 := rfl

private lemma coe_finRotate_lt {n : ℕ} (x : Fin n) (hx : x.1 + 1 < n) :
    (finRotate n x : ℕ) = x.1 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : x = ⟨x.1, by omega⟩ := Fin.ext rfl
  rw [h, finRotate_of_lt (by omega)]

private lemma coe_finRotate_last {n : ℕ} (x : Fin n) (hx : x.1 + 1 = n) :
    (finRotate n x : ℕ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : x = Fin.last m := Fin.ext (by simp; omega)
  rw [h, finRotate_last, Fin.val_zero]

private lemma finRotate_congr {m n : ℕ} (h : m = n) :
    (finCongr h).permCongr (finRotate m) = finRotate n := by
  subst h
  ext x
  simp

private lemma finRotate_pow_zero (a : ℕ) :
    ∀ (k : ℕ) (hk : k < a + 1), ((finRotate (a + 1)) ^ k) 0 = ⟨k, hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < a + 1 := Nat.lt_of_succ_lt hk
    rw [pow_succ', Perm.mul_apply, finRotate_pow_zero a k hk']
    exact finRotate_of_lt (Nat.lt_succ_iff.mp hk)

private lemma finRotate_pow_last (a : ℕ) (u₀ : Fin (a + 1)) :
    ((finRotate (a + 1)) ^ (u₀.1 + 1)) (Fin.last a) = u₀ := by
  rw [pow_succ, Perm.mul_apply, @finRotate_last a, finRotate_pow_zero a u₀.1 u₀.2]

private def spliceSkipEquiv (a b : ℕ) :
    {x : Fin (a + 1) ⊕ Fin (b + 1) //
      x ≠ Sum.inl (Fin.last a) ∧ x ≠ Sum.inr (Fin.last b)} ≃ Fin (a + b) where
  toFun x :=
    match x with
    | ⟨Sum.inl i, hi, _⟩ =>
      finSumFinEquiv (Sum.inl ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
        (fun h ↦ hi (congrArg Sum.inl (Fin.ext h)))⟩)
    | ⟨Sum.inr j, _, hj⟩ =>
      finSumFinEquiv (Sum.inr ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
        (fun h ↦ hj (congrArg Sum.inr (Fin.ext h)))⟩)
  invFun z :=
    match finSumFinEquiv.symm z with
    | Sum.inl i => ⟨Sum.inl i.castSucc, by simp [Fin.ext_iff, i.isLt.ne], by simp⟩
    | Sum.inr j => ⟨Sum.inr j.castSucc, by simp, by simp [Fin.ext_iff, j.isLt.ne]⟩
  left_inv x := by
    rcases x with ⟨(i | j), hi, hj⟩
    · simp only [finSumFinEquiv.symm_apply_apply]
      ext
      rfl
    · simp only [finSumFinEquiv.symm_apply_apply]
      ext
      rfl
  right_inv z := by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective z
    · simp only [finSumFinEquiv.symm_apply_apply]
      rfl
    · simp only [finSumFinEquiv.symm_apply_apply]
      rfl

private lemma coe_spliceSkipEquiv_symm_inl {a b : ℕ} (i : Fin a) :
    ((spliceSkipEquiv a b).symm (finSumFinEquiv (Sum.inl i))).1 = Sum.inl i.castSucc := by
  simp [spliceSkipEquiv]

private lemma coe_spliceSkipEquiv_symm_inr {a b : ℕ} (j : Fin b) :
    ((spliceSkipEquiv a b).symm (finSumFinEquiv (Sum.inr j))).1 = Sum.inr j.castSucc := by
  simp [spliceSkipEquiv]

private lemma finRotate_add_finSumFinEquiv_inl {a b : ℕ} (i : Fin a) :
    finRotate (a + b) (finSumFinEquiv (Sum.inl i)) =
      if h : i.1 + 1 < a then finSumFinEquiv (Sum.inl ⟨i.1 + 1, h⟩)
      else if hb : 0 < b then finSumFinEquiv (Sum.inr ⟨0, hb⟩)
      else finSumFinEquiv (Sum.inl ⟨0, by omega⟩) := by
  ext
  simp only [finSumFinEquiv_apply_left]
  split_ifs with hi hb
  · rw [coe_finRotate_lt _ (by simp; omega)]
    simp
  · rw [coe_finRotate_lt _ (by simp; omega)]
    simp
    omega
  · rw [coe_finRotate_last _ (by simp; omega)]
    simp

private lemma finRotate_add_finSumFinEquiv_inr {a b : ℕ} (j : Fin b) :
    finRotate (a + b) (finSumFinEquiv (Sum.inr j)) =
      if h : j.1 + 1 < b then finSumFinEquiv (Sum.inr ⟨j.1 + 1, h⟩)
      else if ha : 0 < a then finSumFinEquiv (Sum.inl ⟨0, ha⟩)
      else finSumFinEquiv (Sum.inr ⟨0, by omega⟩) := by
  ext
  simp only [finSumFinEquiv_apply_right]
  split_ifs with hj ha
  · rw [coe_finRotate_lt _ (by simp; omega)]
    simp
    omega
  · rw [coe_finRotate_last _ (by simp; omega)]
    simp
  · rw [coe_finRotate_last _ (by simp; omega)]
    simp
    omega

private lemma spliceBridge_orbitCount {a b : ℕ} (hab : 2 ≤ a + b)
    (π : PerfectMatching (Fin (a + 1) ⊕ Fin (b + 1)))
    (hlast : π.val (Sum.inl (Fin.last a)) = Sum.inr (Fin.last b)) :
    ∃ π' : PerfectMatching (Fin (a + b)),
      (∀ x : Fin (a + b),
        (spliceSkipEquiv a b).symm (π'.val x) =
          ⟨π.val ((spliceSkipEquiv a b).symm x).1,
            (π.apply_ne_and_ne_iff hlast ((spliceSkipEquiv a b).symm x).1).mpr
              ((spliceSkipEquiv a b).symm x).2⟩) ∧
      orbitCount (finRotate (a + b) * π'.val) =
        orbitCount (bipartiteCycle (a + 1) (b + 1) * π.val) := by
  let u₁ : Fin (a + 1) ⊕ Fin (b + 1) := Sum.inl (Fin.last a)
  let u₂ : Fin (a + 1) ⊕ Fin (b + 1) := Sum.inr (Fin.last b)
  let πsub : PerfectMatching {x : Fin (a + 1) ⊕ Fin (b + 1) // x ≠ u₁ ∧ x ≠ u₂} :=
    π.restrict hlast
  let π' : PerfectMatching (Fin (a + b)) :=
    PerfectMatching.congr (spliceSkipEquiv a b) πsub
  have hspec1 : ∀ x : Fin (a + b),
      (spliceSkipEquiv a b).symm (π'.val x) =
        ⟨π.val ((spliceSkipEquiv a b).symm x).1,
          (π.apply_ne_and_ne_iff hlast ((spliceSkipEquiv a b).symm x).1).mpr
            ((spliceSkipEquiv a b).symm x).2⟩ := by
    intro x
    apply Subtype.ext
    simp [π', πsub, permCongr_apply]
  refine ⟨π', hspec1, ?_⟩
  let ρ := bipartiteCycle (a + 1) (b + 1) * π.val
  have hρu₁ : ρ u₁ = Sum.inr 0 := by
    simp [ρ, u₁, hlast, bipartiteCycle]
  have hu₁ : ρ u₁ ≠ u₁ := by
    rw [hρu₁]
    simp [u₁]
  let ρ₁ := inducedPerm ρ hu₁
  let u₂' : {x : Fin (a + 1) ⊕ Fin (b + 1) // x ≠ u₁} := ⟨u₂, by simp [u₁, u₂]⟩
  have hρu₂ : ρ u₂ = Sum.inl 0 := by
    have hlast' : π.val u₂ = u₁ := π.apply_eq_of_apply_eq hlast
    simp [ρ, u₂, u₁, hlast', bipartiteCycle]
  have hu₂' : ρ₁ u₂' ≠ u₂' := by
    by_cases ha0 : a = 0
    · have hb2 : 2 ≤ b := by omega
      have hEq : ρ u₂ = u₁ := by simp [u₁, ha0, hρu₂]
      have hval : (ρ₁ u₂' : Fin (a + 1) ⊕ Fin (b + 1)) = Sum.inr 0 := by
        rw [inducedPerm_apply_of_eq ρ hu₁ hEq, hρu₁]
      intro h
      have hv := congrArg Subtype.val h
      rw [hval] at hv
      simp only [u₂', u₂, Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hv
      omega
    · have hne : ρ u₂ ≠ u₁ := by
        rw [hρu₂]
        simp [u₁, Fin.ext_iff, Ne.symm ha0]
      have hval : (ρ₁ u₂' : Fin (a + 1) ⊕ Fin (b + 1)) = Sum.inl 0 := by
        rw [inducedPerm_apply_of_ne ρ hu₁ hne, hρu₂]
      intro h
      have hv := congrArg Subtype.val h
      rw [hval] at hv
      simp [u₂', u₂] at hv
  let ρ₂ := inducedPerm ρ₁ hu₂'
  have horb : orbitCount ρ₂ = orbitCount ρ :=
    (orbitCount_inducedPerm ρ₁ hu₂').trans (orbitCount_inducedPerm ρ hu₁)
  rw [← horb]
  let eSub : {y : {x : Fin (a + 1) ⊕ Fin (b + 1) // x ≠ u₁} // y ≠ u₂'} ≃ Fin (a + b) :=
    { toFun := fun y ↦ spliceSkipEquiv a b ⟨y.1.1, y.1.2, fun h ↦ y.2 (Subtype.ext h)⟩
      invFun := fun z ↦
        ⟨⟨((spliceSkipEquiv a b).symm z).1, ((spliceSkipEquiv a b).symm z).2.1⟩,
          fun h ↦ ((spliceSkipEquiv a b).symm z).2.2 (congrArg Subtype.val h)⟩
      left_inv := fun y ↦ by ext; simp
      right_inv := fun z ↦ by simp }
  have heSub_apply : ∀ y, ((spliceSkipEquiv a b).symm (eSub y)).1 = y.1.1 :=
    fun y ↦ by simp [eSub]
  have hconj : eSub.permCongr ρ₂ = finRotate (a + b) * π'.val := by
    refine Equiv.ext fun z ↦ ?_
    rw [permCongr_apply, Perm.mul_apply]
    have h_esub : ((eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) =
        ((spliceSkipEquiv a b).symm z).1 := rfl
    rcases h : finSumFinEquiv.symm (π'.val z) with i | j
    · have hz : π'.val z = finSumFinEquiv (Sum.inl i) := finSumFinEquiv.symm_apply_eq.mp h
      have hπval : π.val ((spliceSkipEquiv a b).symm z).1 = Sum.inl i.castSucc := by
        have h1 := congrArg Subtype.val (hspec1 z)
        rw [hz, coe_spliceSkipEquiv_symm_inl] at h1
        exact h1.symm
      have hρ_val : ρ ((spliceSkipEquiv a b).symm z).1 =
          Sum.inl (finRotate (a + 1) i.castSucc) := by
        simp [ρ, hπval, bipartiteCycle]
      have hne_u₂ : ρ ((spliceSkipEquiv a b).symm z).1 ≠ u₂ := by
        rw [hρ_val]; simp [u₂]
      by_cases hi : i.1 + 1 < a
      · have hne_u₁ : ρ ((spliceSkipEquiv a b).symm z).1 ≠ u₁ := by
          rw [hρ_val]
          have hrot : (finRotate (a + 1) i.castSucc : ℕ) = i.1 + 1 :=
            coe_finRotate_lt i.castSucc (by simp)
          intro h
          have hv := congrArg Fin.val (Sum.inl.inj h)
          change (finRotate (a + 1) i.castSucc : ℕ) = a at hv
          omega
        have hne_u₂' : ρ₁ (eSub.symm z).1 ≠ u₂' := by
          intro h
          have hv := congrArg Subtype.val h
          change (inducedPerm ρ hu₁ (eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) = u₂ at hv
          rw [inducedPerm_apply_of_ne ρ hu₁ (h_esub ▸ hne_u₁), h_esub] at hv
          exact hne_u₂ hv
        have hρ₂_val : ((ρ₂ (eSub.symm z)).1.1 : Fin (a + 1) ⊕ Fin (b + 1)) =
            Sum.inl ⟨i.1 + 1, by omega⟩ := by
          change (inducedPerm ρ₁ hu₂' (eSub.symm z) : Fin (a + 1) ⊕ Fin (b + 1)) = _
          rw [inducedPerm_apply_of_ne ρ₁ hu₂' hne_u₂']
          change (inducedPerm ρ hu₁ (eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) = _
          rw [inducedPerm_apply_of_ne ρ hu₁ (h_esub ▸ hne_u₁), h_esub, hρ_val]
          exact congrArg Sum.inl (Fin.ext (coe_finRotate_lt i.castSucc (by simp)))
        rw [hz, finRotate_add_finSumFinEquiv_inl i, dite_eq_left hi]
        refine (spliceSkipEquiv a b).symm.injective (Subtype.ext ?_)
        rw [heSub_apply, coe_spliceSkipEquiv_symm_inl]
        exact hρ₂_val
      · have hi_eq : i.1 + 1 = a := by omega
        have heq_u₁ : ρ ((spliceSkipEquiv a b).symm z).1 = u₁ := by
          rw [hρ_val]
          exact congrArg Sum.inl (Fin.ext (by simp [hi_eq]))
        have hρ₁_val : (ρ₁ (eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) = Sum.inr 0 := by
          change (inducedPerm ρ hu₁ (eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) = _
          rw [inducedPerm_apply_of_eq ρ hu₁ (h_esub ▸ heq_u₁), hρu₁]
        by_cases hb : 0 < b
        · have hne_u₂' : ρ₁ (eSub.symm z).1 ≠ u₂' := by
            intro h
            have hv := congrArg Subtype.val h
            rw [hρ₁_val] at hv
            simp only [u₂', u₂, Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hv
            omega
          have hρ₂_val : ((ρ₂ (eSub.symm z)).1.1 : Fin (a + 1) ⊕ Fin (b + 1)) = Sum.inr 0 := by
            change (inducedPerm ρ₁ hu₂' (eSub.symm z) : Fin (a + 1) ⊕ Fin (b + 1)) = _
            rw [inducedPerm_apply_of_ne ρ₁ hu₂' hne_u₂', hρ₁_val]
          rw [hz, finRotate_add_finSumFinEquiv_inl i, dite_eq_right hi, dite_eq_left hb]
          refine (spliceSkipEquiv a b).symm.injective (Subtype.ext ?_)
          rw [heSub_apply, coe_spliceSkipEquiv_symm_inr]
          exact hρ₂_val
        · have hb0 : b = 0 := by omega
          have ha2 : 2 ≤ a := by omega
          have heq_u₂' : ρ₁ (eSub.symm z).1 = u₂' := by
            apply Subtype.ext
            rw [hρ₁_val]
            exact congrArg Sum.inr (Fin.ext (by simp [hb0]))
          have hρ₂_val : ((ρ₂ (eSub.symm z)).1.1 : Fin (a + 1) ⊕ Fin (b + 1)) = Sum.inl 0 := by
            change (inducedPerm ρ₁ hu₂' (eSub.symm z) : Fin (a + 1) ⊕ Fin (b + 1)) = _
            rw [inducedPerm_apply_of_eq ρ₁ hu₂' heq_u₂']
            have hne : ρ u₂ ≠ u₁ := by
              rw [hρu₂]
              simp [u₁, Fin.ext_iff]
              omega
            change (inducedPerm ρ hu₁ ⟨u₂, _⟩ : Fin (a + 1) ⊕ Fin (b + 1)) = _
            rw [inducedPerm_apply_of_ne ρ hu₁ hne, hρu₂]
          rw [hz, finRotate_add_finSumFinEquiv_inl i, dite_eq_right hi, dite_eq_right hb]
          refine (spliceSkipEquiv a b).symm.injective (Subtype.ext ?_)
          rw [heSub_apply, coe_spliceSkipEquiv_symm_inl]
          exact hρ₂_val
    · have hz : π'.val z = finSumFinEquiv (Sum.inr j) := finSumFinEquiv.symm_apply_eq.mp h
      have hπval : π.val ((spliceSkipEquiv a b).symm z).1 = Sum.inr j.castSucc := by
        have h1 := congrArg Subtype.val (hspec1 z)
        rw [hz, coe_spliceSkipEquiv_symm_inr] at h1
        exact h1.symm
      have hρ_val : ρ ((spliceSkipEquiv a b).symm z).1 =
          Sum.inr (finRotate (b + 1) j.castSucc) := by
        simp [ρ, hπval, bipartiteCycle]
      have hne_u₁ : ρ ((spliceSkipEquiv a b).symm z).1 ≠ u₁ := by
        rw [hρ_val]; simp [u₁]
      by_cases hj : j.1 + 1 < b
      · have hne_u₂ : ρ ((spliceSkipEquiv a b).symm z).1 ≠ u₂ := by
          rw [hρ_val]
          have hrot : (finRotate (b + 1) j.castSucc : ℕ) = j.1 + 1 :=
            coe_finRotate_lt j.castSucc (by simp)
          intro h
          have hv := congrArg Fin.val (Sum.inr.inj h)
          change (finRotate (b + 1) j.castSucc : ℕ) = b at hv
          omega
        have hne_u₂' : ρ₁ (eSub.symm z).1 ≠ u₂' := by
          intro h
          have hv := congrArg Subtype.val h
          change (inducedPerm ρ hu₁ (eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) = u₂ at hv
          rw [inducedPerm_apply_of_ne ρ hu₁ (h_esub ▸ hne_u₁), h_esub] at hv
          exact hne_u₂ hv
        have hρ₂_val : ((ρ₂ (eSub.symm z)).1.1 : Fin (a + 1) ⊕ Fin (b + 1)) =
            Sum.inr ⟨j.1 + 1, by omega⟩ := by
          change (inducedPerm ρ₁ hu₂' (eSub.symm z) : Fin (a + 1) ⊕ Fin (b + 1)) = _
          rw [inducedPerm_apply_of_ne ρ₁ hu₂' hne_u₂']
          change (inducedPerm ρ hu₁ (eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) = _
          rw [inducedPerm_apply_of_ne ρ hu₁ (h_esub ▸ hne_u₁), h_esub, hρ_val]
          exact congrArg Sum.inr (Fin.ext (coe_finRotate_lt j.castSucc (by simp)))
        rw [hz, finRotate_add_finSumFinEquiv_inr j, dite_eq_left hj]
        refine (spliceSkipEquiv a b).symm.injective (Subtype.ext ?_)
        rw [heSub_apply, coe_spliceSkipEquiv_symm_inr]
        exact hρ₂_val
      · have hj_eq : j.1 + 1 = b := by omega
        have heq_u₂ : ρ ((spliceSkipEquiv a b).symm z).1 = u₂ := by
          rw [hρ_val]
          exact congrArg Sum.inr (Fin.ext (by simp [hj_eq]))
        have hρ₁_val : ρ₁ (eSub.symm z).1 = u₂' := by
          apply Subtype.ext
          change (inducedPerm ρ hu₁ (eSub.symm z).1 : Fin (a + 1) ⊕ Fin (b + 1)) = u₂
          rw [inducedPerm_apply_of_ne ρ hu₁ (h_esub ▸ hne_u₁), h_esub, heq_u₂]
        by_cases ha : 0 < a
        · have hρ₂_val : ((ρ₂ (eSub.symm z)).1.1 : Fin (a + 1) ⊕ Fin (b + 1)) = Sum.inl 0 := by
            change (inducedPerm ρ₁ hu₂' (eSub.symm z) : Fin (a + 1) ⊕ Fin (b + 1)) = _
            rw [inducedPerm_apply_of_eq ρ₁ hu₂' hρ₁_val]
            have hne : ρ u₂ ≠ u₁ := by
              rw [hρu₂]
              simp [u₁, Fin.ext_iff, Ne.symm (by omega : a ≠ 0)]
            change (inducedPerm ρ hu₁ ⟨u₂, _⟩ : Fin (a + 1) ⊕ Fin (b + 1)) = _
            rw [inducedPerm_apply_of_ne ρ hu₁ hne, hρu₂]
          rw [hz, finRotate_add_finSumFinEquiv_inr j, dite_eq_right hj, dite_eq_left ha]
          refine (spliceSkipEquiv a b).symm.injective (Subtype.ext ?_)
          rw [heSub_apply, coe_spliceSkipEquiv_symm_inl]
          exact hρ₂_val
        · have ha0 : a = 0 := by omega
          have hb2 : 2 ≤ b := by omega
          have hρ₂_val : ((ρ₂ (eSub.symm z)).1.1 : Fin (a + 1) ⊕ Fin (b + 1)) = Sum.inr 0 := by
            change (inducedPerm ρ₁ hu₂' (eSub.symm z) : Fin (a + 1) ⊕ Fin (b + 1)) = _
            rw [inducedPerm_apply_of_eq ρ₁ hu₂' hρ₁_val]
            have heq : ρ u₂ = u₁ := by simp [u₁, ha0, hρu₂]
            change (inducedPerm ρ hu₁ ⟨u₂, _⟩ : Fin (a + 1) ⊕ Fin (b + 1)) = _
            rw [inducedPerm_apply_of_eq ρ hu₁ heq, hρu₁]
          rw [hz, finRotate_add_finSumFinEquiv_inr j, dite_eq_right hj, dite_eq_right ha]
          refine (spliceSkipEquiv a b).symm.injective (Subtype.ext ?_)
          rw [heSub_apply, coe_spliceSkipEquiv_symm_inr]
          exact hρ₂_val
  rw [← hconj, Equiv.orbitCount_permCongr]

private lemma permCongr_mul {α β : Type*} (e : α ≃ β) (σ τ : Perm α) :
    e.permCongr (σ * τ) = e.permCongr σ * e.permCongr τ :=
  Equiv.ext fun x ↦ by simp [permCongr_apply]

private def bridgeBlockEquiv {m₁ m₂ : ℕ} (u₀ : Fin m₁) (v₀ : Fin m₂) :
    Fin m₁ ⊕ Fin m₂ ≃ Fin ((m₁ - 1) + 1) ⊕ Fin ((m₂ - 1) + 1) :=
  let a := m₁ - 1
  let b := m₂ - 1
  have ha1 : a + 1 = m₁ := Nat.sub_add_cancel (Fin.pos u₀)
  have hb1 : b + 1 = m₂ := Nat.sub_add_cancel (Fin.pos v₀)
  let rotL : Perm (Fin (a + 1)) := (finRotate (a + 1)) ^ (u₀.1 + 1)
  let rotR : Perm (Fin (b + 1)) := (finRotate (b + 1)) ^ (v₀.1 + 1)
  Equiv.sumCongr ((finCongr ha1.symm).trans rotL.symm)
    ((finCongr hb1.symm).trans rotR.symm)

private def spliceBridgeFun (a b : ℕ) (π' : PerfectMatching (Fin (a + b)))
    (z : Fin (a + 1) ⊕ Fin (b + 1)) : Fin (a + 1) ⊕ Fin (b + 1) :=
  let σ : Perm {w : Fin (a + 1) ⊕ Fin (b + 1) //
      w ≠ Sum.inl (Fin.last a) ∧ w ≠ Sum.inr (Fin.last b)} :=
    (spliceSkipEquiv a b).symm.permCongr π'.val
  swap (Sum.inl (Fin.last a)) (Sum.inr (Fin.last b)) (Perm.ofSubtype σ z)

private lemma spliceBridgeFun_inl (a b : ℕ) (π' : PerfectMatching (Fin (a + b))) :
    spliceBridgeFun a b π' (Sum.inl (Fin.last a)) = Sum.inr (Fin.last b) := by
  dsimp [spliceBridgeFun]
  rw [Perm.ofSubtype_apply_of_not_mem _ (by simp), swap_apply_left]

private lemma spliceBridgeFun_inr (a b : ℕ) (π' : PerfectMatching (Fin (a + b))) :
    spliceBridgeFun a b π' (Sum.inr (Fin.last b)) = Sum.inl (Fin.last a) := by
  dsimp [spliceBridgeFun]
  rw [Perm.ofSubtype_apply_of_not_mem _ (by simp), swap_apply_right]

private lemma spliceBridgeFun_mid (a b : ℕ) (π' : PerfectMatching (Fin (a + b)))
    {z : Fin (a + 1) ⊕ Fin (b + 1)}
    (h1 : z ≠ Sum.inl (Fin.last a)) (h2 : z ≠ Sum.inr (Fin.last b)) :
    spliceBridgeFun a b π' z =
      ((spliceSkipEquiv a b).symm (π'.val (spliceSkipEquiv a b ⟨z, ⟨h1, h2⟩⟩))).1 := by
  dsimp [spliceBridgeFun]
  have hmem : z ∈ {w : Fin (a + 1) ⊕ Fin (b + 1) |
      w ≠ Sum.inl (Fin.last a) ∧ w ≠ Sum.inr (Fin.last b)} := ⟨h1, h2⟩
  set σ : Perm {w : Fin (a + 1) ⊕ Fin (b + 1) //
      w ≠ Sum.inl (Fin.last a) ∧ w ≠ Sum.inr (Fin.last b)} :=
    (spliceSkipEquiv a b).symm.permCongr π'.val
  have hτ_eq : Perm.ofSubtype σ z = (σ ⟨z, hmem⟩).1 := Perm.ofSubtype_apply_of_mem σ hmem
  have hτz : Perm.ofSubtype σ z ≠ Sum.inl (Fin.last a) ∧
      Perm.ofSubtype σ z ≠ Sum.inr (Fin.last b) := hτ_eq ▸ (σ ⟨z, hmem⟩).2
  rw [swap_apply_of_ne_of_ne hτz.1 hτz.2, hτ_eq]
  rfl

private def spliceBridgePM (a b : ℕ) (π' : PerfectMatching (Fin (a + b))) :
    PerfectMatching (Fin (a + 1) ⊕ Fin (b + 1)) :=
  PerfectMatching.ofInvolutive (f := spliceBridgeFun a b π')
    (fun z ↦ by
      rcases eq_or_ne z (Sum.inl (Fin.last a)) with rfl | h1
      · rw [spliceBridgeFun_inl, spliceBridgeFun_inr]
      · rcases eq_or_ne z (Sum.inr (Fin.last b)) with rfl | h2
        · rw [spliceBridgeFun_inr, spliceBridgeFun_inl]
        · have hmem : z ∈ {w : Fin (a + 1) ⊕ Fin (b + 1) |
              w ≠ Sum.inl (Fin.last a) ∧ w ≠ Sum.inr (Fin.last b)} := ⟨h1, h2⟩
          set y := (spliceSkipEquiv a b).symm (π'.val (spliceSkipEquiv a b ⟨z, hmem⟩))
          rw [spliceBridgeFun_mid a b π' h1 h2, spliceBridgeFun_mid a b π' y.2.1 y.2.2]
          have hy_sub : (⟨y.1, ⟨y.2.1, y.2.2⟩⟩ :
              {w : Fin (a + 1) ⊕ Fin (b + 1) //
                w ≠ Sum.inl (Fin.last a) ∧ w ≠ Sum.inr (Fin.last b)}) = y := rfl
          rw [hy_sub, Equiv.apply_symm_apply, π'.apply_apply, Equiv.symm_apply_apply])
    (fun z h ↦ by
      rcases eq_or_ne z (Sum.inl (Fin.last a)) with rfl | h1
      · rw [spliceBridgeFun_inl] at h; exact Sum.inl_ne_inr h.symm
      · rcases eq_or_ne z (Sum.inr (Fin.last b)) with rfl | h2
        · rw [spliceBridgeFun_inr] at h; exact Sum.inl_ne_inr h
        · rw [spliceBridgeFun_mid a b π' h1 h2] at h
          have hsub : (spliceSkipEquiv a b).symm (π'.val (spliceSkipEquiv a b ⟨z, ⟨h1, h2⟩⟩)) =
              ⟨z, ⟨h1, h2⟩⟩ := Subtype.ext h
          have hπ := (spliceSkipEquiv a b).symm.injective
            (hsub.trans ((spliceSkipEquiv a b).symm_apply_apply ⟨z, ⟨h1, h2⟩⟩).symm)
          exact π'.apply_ne _ hπ)

private lemma spliceBridgePM_apply (a b : ℕ) (π' : PerfectMatching (Fin (a + b)))
    (z : Fin (a + 1) ⊕ Fin (b + 1)) :
    (spliceBridgePM a b π').val z = spliceBridgeFun a b π' z :=
  PerfectMatching.ofInvolutive_apply _ _ z

private lemma congr_finCongr_cancel {m n : ℕ} (h : m = n) (π : PerfectMatching (Fin m)) :
    PerfectMatching.congr (finCongr h.symm) (PerfectMatching.congr (finCongr h) π) = π := by
  subst h
  apply Subtype.ext
  ext x
  simp

private def bridgeReconstruct {m₁ m₂ : ℕ}
    (x : Σ (_ : Fin m₁) (_ : Fin m₂), PerfectMatching (Fin (m₁ + m₂ - 2))) :
    PerfectMatching (Fin m₁ ⊕ Fin m₂) :=
  let u₀ := x.1
  let v₀ := x.2.1
  let π' := x.2.2
  let a := m₁ - 1
  let b := m₂ - 1
  have hab : a + b = m₁ + m₂ - 2 := by
    have hm1 : 0 < m₁ := Fin.pos u₀
    have hm2 : 0 < m₂ := Fin.pos v₀
    omega
  PerfectMatching.congr (bridgeBlockEquiv u₀ v₀).symm
    (spliceBridgePM a b (PerfectMatching.congr (finCongr hab.symm) π'))

private lemma bipartiteCut_hlast0 {m₁ m₂ : ℕ} (π : PerfectMatching (Fin m₁ ⊕ Fin m₂))
    {u₀ : Fin m₁} {v₀ : Fin m₂} (huv₀ : π.val (Sum.inl u₀) = Sum.inr v₀) :
    (PerfectMatching.congr (bridgeBlockEquiv u₀ v₀) π).val (Sum.inl (Fin.last (m₁ - 1))) =
      Sum.inr (Fin.last (m₂ - 1)) := by
  set a := m₁ - 1
  set b := m₂ - 1
  have ha1 : a + 1 = m₁ := Nat.sub_add_cancel (Fin.pos u₀)
  have hb1 : b + 1 = m₂ := Nat.sub_add_cancel (Fin.pos v₀)
  let rotL : Perm (Fin (a + 1)) := (finRotate (a + 1)) ^ (u₀.1 + 1)
  let rotR : Perm (Fin (b + 1)) := (finRotate (b + 1)) ^ (v₀.1 + 1)
  have hL : rotL (Fin.last a) = u₀.cast ha1.symm := by
    ext
    simpa [rotL] using congrArg Fin.val (finRotate_pow_last a (u₀.cast ha1.symm))
  have hR : rotR (Fin.last b) = v₀.cast hb1.symm := by
    ext
    simpa [rotR] using congrArg Fin.val (finRotate_pow_last b (v₀.cast hb1.symm))
  have h1 : (finCongr ha1.symm).symm (rotL (Fin.last a)) = u₀ := by ext; simp [hL]
  have h2 : rotR.symm ((finCongr hb1.symm) v₀) = Fin.last b := by
    have hv : (finCongr hb1.symm) v₀ = rotR (Fin.last b) := by
      rw [hR]
      ext
      simp
    rw [hv, Equiv.symm_apply_apply]
  simp only [bridgeBlockEquiv, PerfectMatching.congr_val, permCongr_apply, Equiv.sumCongr_symm,
    Equiv.symm_trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_symm]
  rw [h1, huv₀]
  exact congrArg Sum.inr h2

private noncomputable def bipartiteCut {m₁ m₂ : ℕ} (hm : 4 ≤ m₁ + m₂)
    (π : PerfectMatching (Fin m₁ ⊕ Fin m₂)) (hconn : IsConnectedBipartite π) :
    Σ (_ : Fin m₁) (_ : Fin m₂), PerfectMatching (Fin (m₁ + m₂ - 2)) :=
  let u₀ := Classical.choose hconn
  have hu₀ : ∃ j : Fin m₂, π.val (Sum.inl u₀) = Sum.inr j := Classical.choose_spec hconn
  let v₀ := Classical.choose hu₀
  have huv₀ : π.val (Sum.inl u₀) = Sum.inr v₀ := Classical.choose_spec hu₀
  let a := m₁ - 1
  let b := m₂ - 1
  have hm1 : 0 < m₁ := Fin.pos u₀
  have hm2 : 0 < m₂ := Fin.pos v₀
  have hab : a + b = m₁ + m₂ - 2 := by omega
  let π0 : PerfectMatching (Fin (a + 1) ⊕ Fin (b + 1)) :=
    PerfectMatching.congr (bridgeBlockEquiv u₀ v₀) π
  have hlast0 : π0.val (Sum.inl (Fin.last a)) = Sum.inr (Fin.last b) :=
    bipartiteCut_hlast0 π huv₀
  let π'ab := Classical.choose (spliceBridge_orbitCount (by omega : 2 ≤ a + b) π0 hlast0)
  ⟨u₀, v₀, PerfectMatching.congr (finCongr hab) π'ab⟩

private lemma bridgeReconstruct_bipartiteCut {m₁ m₂ : ℕ} (hm : 4 ≤ m₁ + m₂)
    (π : PerfectMatching (Fin m₁ ⊕ Fin m₂)) (hconn : IsConnectedBipartite π) :
    bridgeReconstruct (bipartiteCut hm π hconn) = π := by
  dsimp [bipartiteCut]
  set u₀ := Classical.choose hconn
  have hu₀ : ∃ j : Fin m₂, π.val (Sum.inl u₀) = Sum.inr j := Classical.choose_spec hconn
  set v₀ := Classical.choose hu₀
  have huv₀ : π.val (Sum.inl u₀) = Sum.inr v₀ := Classical.choose_spec hu₀
  set a := m₁ - 1
  set b := m₂ - 1
  have hm1 : 0 < m₁ := Fin.pos u₀
  have hm2 : 0 < m₂ := Fin.pos v₀
  have hab : a + b = m₁ + m₂ - 2 := by omega
  let π0 : PerfectMatching (Fin (a + 1) ⊕ Fin (b + 1)) :=
    PerfectMatching.congr (bridgeBlockEquiv u₀ v₀) π
  have hlast0 : π0.val (Sum.inl (Fin.last a)) = Sum.inr (Fin.last b) :=
    bipartiteCut_hlast0 π huv₀
  have spec := (Classical.choose_spec
    (spliceBridge_orbitCount (by omega : 2 ≤ a + b) π0 hlast0)).1
  set π'ab := Classical.choose
    (spliceBridge_orbitCount (by omega : 2 ≤ a + b) π0 hlast0)
  rw [← (PerfectMatching.congr (bridgeBlockEquiv u₀ v₀)).injective.eq_iff]
  change (PerfectMatching.congr (bridgeBlockEquiv u₀ v₀))
      (PerfectMatching.congr (bridgeBlockEquiv u₀ v₀).symm (spliceBridgePM a b _)) = π0
  rw [← PerfectMatching.congr_symm, Equiv.apply_symm_apply, congr_finCongr_cancel hab π'ab]
  apply Subtype.ext
  ext z
  change (spliceBridgePM a b π'ab).val z = π0.val z
  rw [spliceBridgePM_apply]
  rcases eq_or_ne z (Sum.inl (Fin.last a)) with rfl | h1
  · rw [spliceBridgeFun_inl, hlast0]
  · rcases eq_or_ne z (Sum.inr (Fin.last b)) with rfl | h2
    · rw [spliceBridgeFun_inr, π0.apply_eq_of_apply_eq hlast0]
    · rw [spliceBridgeFun_mid a b π'ab h1 h2]
      set x := spliceSkipEquiv a b ⟨z, ⟨h1, h2⟩⟩
      have hx : ((spliceSkipEquiv a b).symm x).1 = z := by simp [x]
      exact (congrArg Subtype.val (spec x)).trans (congrArg π0.val hx)

private lemma pairGenus_bipartiteCut {m₁ m₂ : ℕ} (hm : 4 ≤ m₁ + m₂)
    (heven : Even (m₁ + m₂)) (π : PerfectMatching (Fin m₁ ⊕ Fin m₂))
    (hconn : IsConnectedBipartite π) :
    have h2m : 2 * ((m₁ + m₂ - 2) / 2) = m₁ + m₂ - 2 := by
      obtain ⟨k, hk⟩ := heven; omega
    pairGenus (n := (m₁ + m₂ - 2) / 2)
      (PerfectMatching.congr (finCongr h2m.symm) (bipartiteCut hm π hconn).2.2) =
      bipartiteGenus π := by
  intro h2m
  dsimp [bipartiteCut]
  set u₀ := Classical.choose hconn
  have hu₀ : ∃ j : Fin m₂, π.val (Sum.inl u₀) = Sum.inr j := Classical.choose_spec hconn
  set v₀ := Classical.choose hu₀
  have huv₀ : π.val (Sum.inl u₀) = Sum.inr v₀ := Classical.choose_spec hu₀
  set a := m₁ - 1
  set b := m₂ - 1
  have hm1 : 0 < m₁ := Fin.pos u₀
  have hm2 : 0 < m₂ := Fin.pos v₀
  have hab : a + b = m₁ + m₂ - 2 := by omega
  let π0 : PerfectMatching (Fin (a + 1) ⊕ Fin (b + 1)) :=
    PerfectMatching.congr (bridgeBlockEquiv u₀ v₀) π
  have hlast0 : π0.val (Sum.inl (Fin.last a)) = Sum.inr (Fin.last b) :=
    bipartiteCut_hlast0 π huv₀
  have spec := (Classical.choose_spec
    (spliceBridge_orbitCount (by omega : 2 ≤ a + b) π0 hlast0)).2
  set π'ab := Classical.choose
    (spliceBridge_orbitCount (by omega : 2 ≤ a + b) π0 hlast0)
  have horb_rot : orbitCount (bipartiteCycle (a + 1) (b + 1) * π0.val) =
      orbitCount (bipartiteCycle m₁ m₂ * π.val) := by
    have ha1 : a + 1 = m₁ := Nat.sub_add_cancel hm1
    have hb1 : b + 1 = m₂ := Nat.sub_add_cancel hm2
    let rotL : Perm (Fin (a + 1)) := (finRotate (a + 1)) ^ (u₀.1 + 1)
    let rotR : Perm (Fin (b + 1)) := (finRotate (b + 1)) ^ (v₀.1 + 1)
    have hcommL : finRotate (a + 1) * rotL = rotL * finRotate (a + 1) := by
      simp [rotL, ← pow_succ, ← pow_succ']
    have hcommR : finRotate (b + 1) * rotR = rotR * finRotate (b + 1) := by
      simp [rotR, ← pow_succ, ← pow_succ']
    have hcyc : (bridgeBlockEquiv u₀ v₀).permCongr (bipartiteCycle m₁ m₂) =
        bipartiteCycle (a + 1) (b + 1) := by
      refine Equiv.ext fun z ↦ ?_
      rw [permCongr_apply]
      rcases z with i | j
      · have h1 : (finCongr ha1.symm) (finRotate m₁ ((finCongr ha1.symm).symm (rotL i))) =
            finRotate (a + 1) (rotL i) := by
          have := congrArg (fun p : Perm (Fin (a + 1)) ↦ p (rotL i)) (finRotate_congr ha1.symm)
          simpa [permCongr_apply] using this
        have hi : finRotate (a + 1) (rotL i) = rotL (finRotate (a + 1) i) := by
          have := congrArg (fun p : Perm (Fin (a + 1)) ↦ p i) hcommL
          simpa [Perm.mul_apply] using this
        change Sum.inl (rotL.symm ((finCongr ha1.symm)
          (finRotate m₁ ((finCongr ha1.symm).symm (rotL i))))) =
          Sum.inl (finRotate (a + 1) i)
        rw [h1, hi, Equiv.symm_apply_apply]
      · have h2 : (finCongr hb1.symm) (finRotate m₂ ((finCongr hb1.symm).symm (rotR j))) =
            finRotate (b + 1) (rotR j) := by
          have := congrArg (fun p : Perm (Fin (b + 1)) ↦ p (rotR j)) (finRotate_congr hb1.symm)
          simpa [permCongr_apply] using this
        have hj : finRotate (b + 1) (rotR j) = rotR (finRotate (b + 1) j) := by
          have := congrArg (fun p : Perm (Fin (b + 1)) ↦ p j) hcommR
          simpa [Perm.mul_apply] using this
        change Sum.inr (rotR.symm ((finCongr hb1.symm)
          (finRotate m₂ ((finCongr hb1.symm).symm (rotR j))))) =
          Sum.inr (finRotate (b + 1) j)
        rw [h2, hj, Equiv.symm_apply_apply]
    rw [PerfectMatching.congr_val, ← hcyc, ← permCongr_mul, Equiv.orbitCount_permCongr]
  rw [pairGenus_def, bipartiteGenus_def]
  have horb_eq : orbitCount (finRotate (2 * ((m₁ + m₂ - 2) / 2)) *
      (PerfectMatching.congr (finCongr h2m.symm)
        (PerfectMatching.congr (finCongr hab) π'ab)).val) =
      orbitCount (bipartiteCycle m₁ m₂ * π.val) := by
    rw [PerfectMatching.congr_val, PerfectMatching.congr_val,
      ← finRotate_congr h2m.symm, ← permCongr_mul,
      Equiv.orbitCount_permCongr, ← finRotate_congr hab,
      ← permCongr_mul, Equiv.orbitCount_permCongr, spec, horb_rot]
  have hlen : (m₁ + m₂ - 2) / 2 + 1 = (m₁ + m₂) / 2 := by omega
  rw [horb_eq, hlen]

/-- Counting bound for connected two-boundary pair partitions of genus $h$: for $m_1 + m_2 = 2m$
with $m \ge 2$,
$\#\mathrm{Pair}_{\mathrm{conn}, h}(m_1, m_2) \le m_1 m_2 \cdot \#\mathrm{Pair}_h(2(m - 1))$. -/
theorem card_bipartiteGenus_le (h m₁ m₂ : ℕ) (hm : 4 ≤ m₁ + m₂) :
    Fintype.card {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) //
      IsConnectedBipartite π ∧ bipartiteGenus π = h} ≤
      m₁ * m₂ * Fintype.card
        {π' : PerfectMatching (Fin (2 * ((m₁ + m₂ - 2) / 2))) // pairGenus π' = h} := by
  by_cases heven : Even (m₁ + m₂)
  · have h2m : 2 * ((m₁ + m₂ - 2) / 2) = m₁ + m₂ - 2 := by
      obtain ⟨k, hk⟩ := heven; omega
    let cut : {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) //
        IsConnectedBipartite π ∧ bipartiteGenus π = h} →
        Σ (u : Fin m₁) (v : Fin m₂),
          {π' : PerfectMatching (Fin (2 * ((m₁ + m₂ - 2) / 2))) // pairGenus π' = h} :=
      fun ⟨π, hconn, hb⟩ ↦
        ⟨(bipartiteCut hm π hconn).1, (bipartiteCut hm π hconn).2.1,
          ⟨PerfectMatching.congr (finCongr h2m.symm) (bipartiteCut hm π hconn).2.2,
            (pairGenus_bipartiteCut hm heven π hconn).trans hb⟩⟩
    have hinj : Function.Injective cut := by
      rintro ⟨π₁, hconn₁, hb₁⟩ ⟨π₂, hconn₂, hb₂⟩ hEq
      have hu : (cut ⟨π₁, hconn₁, hb₁⟩).1 = (cut ⟨π₂, hconn₂, hb₂⟩).1 :=
        congrArg Sigma.fst hEq
      change (bipartiteCut hm π₁ hconn₁).1 = (bipartiteCut hm π₂ hconn₂).1 at hu
      have hsnd : (cut ⟨π₁, hconn₁, hb₁⟩).2 ≍ (cut ⟨π₂, hconn₂, hb₂⟩).2 :=
        (Sigma.ext_iff.mp hEq).2
      have hv : (cut ⟨π₁, hconn₁, hb₁⟩).2.1 = (cut ⟨π₂, hconn₂, hb₂⟩).2.1 :=
        congrArg Sigma.fst (eq_of_heq hsnd)
      change (bipartiteCut hm π₁ hconn₁).2.1 = (bipartiteCut hm π₂ hconn₂).2.1 at hv
      have h3 : (cut ⟨π₁, hconn₁, hb₁⟩).2.2.1 = (cut ⟨π₂, hconn₂, hb₂⟩).2.2.1 :=
        Subtype.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp (eq_of_heq hsnd)).2)
      change PerfectMatching.congr (finCongr h2m.symm) (bipartiteCut hm π₁ hconn₁).2.2 =
          PerfectMatching.congr (finCongr h2m.symm) (bipartiteCut hm π₂ hconn₂).2.2 at h3
      have hπ' := (PerfectMatching.congr (finCongr h2m.symm)).injective h3
      have hcut : bipartiteCut hm π₁ hconn₁ = bipartiteCut hm π₂ hconn₂ := by
        rcases h1 : bipartiteCut hm π₁ hconn₁ with ⟨u₁, v₁, p₁⟩
        rcases h2 : bipartiteCut hm π₂ hconn₂ with ⟨u₂, v₂, p₂⟩
        rw [h1, h2] at hu hv hπ'
        dsimp only at hu hv hπ'
        subst hu hv hπ'
        rfl
      apply Subtype.ext
      change π₁ = π₂
      rw [← bridgeReconstruct_bipartiteCut hm π₁ hconn₁,
        ← bridgeReconstruct_bipartiteCut hm π₂ hconn₂, hcut]
    calc Fintype.card {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) //
          IsConnectedBipartite π ∧ bipartiteGenus π = h}
        ≤ Fintype.card (Σ (u : Fin m₁) (v : Fin m₂),
            {π' : PerfectMatching (Fin (2 * ((m₁ + m₂ - 2) / 2))) // pairGenus π' = h}) :=
          Fintype.card_le_of_injective cut hinj
      _ = m₁ * m₂ * Fintype.card
            {π' : PerfectMatching (Fin (2 * ((m₁ + m₂ - 2) / 2))) // pairGenus π' = h} := by
          simp [Fintype.card_sigma, mul_assoc]
  · have hemp : IsEmpty (PerfectMatching (Fin m₁ ⊕ Fin m₂)) :=
      isEmpty_perfectMatching_of_not_even (by simpa using heven)
    have hempSub : IsEmpty {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) //
        IsConnectedBipartite π ∧ bipartiteGenus π = h} := ⟨fun ⟨π, _⟩ ↦ hemp.false π⟩
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

end ConnectedTwoBoundaryAndBridgeDeletion

end Papers.arxiv_2608_02861
