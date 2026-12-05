module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_08385.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List

/-!
# Long-Cycle Peeling, Fixed-Point Reduction, and PORC Stabilization

Formalization of the long-cycle peeling mechanism, iterated peeling and cycle-length accounting,
uniform lower-bound witnesses, fixed-point reduction, and integer-sequence stabilization from
Section 1 of Andrei Smolensky, *Cayley graph diameters for fixed cycle types are eventually
quasipolynomial* (`arXiv:2610.08385`).

## Main declarations

- `Papers.«arxiv-2610.08385».long_cycle_peeling`
- `Papers.«arxiv-2610.08385».peelCount`, `Papers.«arxiv-2610.08385».totalPeelCount`,
  `Papers.«arxiv-2610.08385».consecutive_long_cycle_peeling`
- `Papers.«arxiv-2610.08385».sum_long_cycle_lengths_le`,
  `Papers.«arxiv-2610.08385».card_eq_fixedPoints_add_short_add_long`
- `Papers.«arxiv-2610.08385».exists_even_perm_large_transpositionLength`,
  `Papers.«arxiv-2610.08385».exists_perm_replicate_mem_subgroup`
- `Papers.«arxiv-2610.08385».wordLength_le_cayleyDiam_sub_of_fixedPoints`,
  `Papers.«arxiv-2610.08385».wordLength_cycleClass_le_cayleyDiam_sub_of_fixedPoints`
- `Papers.«arxiv-2610.08385».eventually_constant_of_antitone_bddBelow`,
  `Papers.«arxiv-2610.08385».eventuallyAffinePorcWithSlope_of_recurrence_and_lower_bound`

## Source correspondence

- `conjugacy_diameter_porc.tex` (lines 325–439):
  - `\label{lemma:uniform-lower-certificate}` witnesses (L325–350).
  - `\label{lemma:long-cycle-peeling}` (L352–366) and `\label{rmk:consecutive-peeling}` (L367–375).
  - `\label{lemma:uniform-upper-recurrence}` fixed-point reduction and cycle accounting (L390–422).
  - Proof of `\label{thm:diameters-affine-porc}` PORC stabilization (L424–439).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset

/-! ### 1. Long-Cycle Peeling -/

section LongCyclePeeling

private lemma commute_formPerm_swap_of_notMem {α : Type*} [DecidableEq α] {y z : α} {l : List α}
    (hy : y ∉ l) (hz : z ∉ l) : Commute l.formPerm (Equiv.swap y z) := by
  ext x
  have hfy : l.formPerm y = y := List.formPerm_apply_of_notMem hy
  have hfz : l.formPerm z = z := List.formPerm_apply_of_notMem hz
  simp only [Perm.mul_apply]
  by_cases hxy : x = y
  · subst hxy; simp [hfy, hfz]
  · by_cases hxz : x = z
    · subst hxz; simp [hfy, hfz]
    · have hfxy : l.formPerm x ≠ y := fun h ↦ hxy (l.formPerm.injective (h.trans hfy.symm))
      have hfxz : l.formPerm x ≠ z := fun h ↦ hxz (l.formPerm.injective (h.trans hfz.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_of_ne_of_ne hfxy hfxz]

private lemma swap_mul_formPerm_eq {α : Type*} [DecidableEq α] {y z : α} {rest : List α}
    (hyz : y ≠ z) (hy : y ∉ rest) (hz : z ∉ rest) :
    Equiv.swap y z * (z :: rest).formPerm = (y :: rest).formPerm * Equiv.swap y z := by
  rcases rest with _ | ⟨w, rest'⟩
  · simp [List.formPerm_singleton]
  · rw [List.formPerm_cons_cons, List.formPerm_cons_cons]
    have hcomm := commute_formPerm_swap_of_notMem hy hz
    have hyw : y ≠ w := fun h ↦ hy (h ▸ List.mem_cons_self)
    have hzw : z ≠ w := fun h ↦ hz (h ▸ List.mem_cons_self)
    have hsw : Equiv.swap y z * Equiv.swap z w = Equiv.swap y w * Equiv.swap y z := by
      ext x; simp only [Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    calc
      Equiv.swap y z * (Equiv.swap z w * (w :: rest').formPerm)
          = (Equiv.swap y w * Equiv.swap y z) * (w :: rest').formPerm := by rw [← mul_assoc, hsw]
      _ = Equiv.swap y w * ((w :: rest').formPerm * Equiv.swap y z) := by
            rw [mul_assoc, hcomm.symm.eq]
      _ = (Equiv.swap y w * (w :: rest').formPerm) * Equiv.swap y z := by rw [mul_assoc]

private lemma formPerm_append_eq_mul {α : Type*} [DecidableEq α] :
    ∀ (t : List α) (y : α) (rest : List α), ((y :: t) ++ rest).Nodup →
      ((y :: t) ++ rest).formPerm = (y :: rest).formPerm * (y :: t).formPerm
  | [], _, _, _ => by simp [List.formPerm_singleton]
  | z :: t', y, rest, hnd => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have hyz : y ≠ z := fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
    have hy_rest : y ∉ rest := fun h ↦
      hnd.1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    have hnd' : ((z :: t') ++ rest).Nodup := hnd.2
    have hz_rest : z ∉ rest := fun h ↦
      (List.nodup_cons.mp hnd').1 (List.mem_append_right _ h)
    calc
      ((y :: z :: t') ++ rest).formPerm
          = Equiv.swap y z * ((z :: rest).formPerm * (z :: t').formPerm) := by
            rw [List.cons_append, List.cons_append, List.formPerm_cons_cons, ← List.cons_append,
              formPerm_append_eq_mul t' z rest hnd']
      _ = ((y :: rest).formPerm * Equiv.swap y z) * (z :: t').formPerm := by
            rw [← mul_assoc, swap_mul_formPerm_eq hyz hy_rest hz_rest]
      _ = (y :: rest).formPerm * (y :: z :: t').formPerm := by
            rw [mul_assoc, ← List.formPerm_cons_cons]

private lemma peel_list_formPerm {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (parts : List ℕ) (L : List α),
      L.Nodup → (∀ p ∈ parts, 2 ≤ p) → parts.sum ≤ L.length →
      ∃ (f : Perm α) (L' : List α),
        L'.Nodup ∧ f.cycleType = (parts : Multiset ℕ) ∧
        f.support ⊆ (L.take parts.sum).toFinset ∧ L'.toFinset ⊆ L.toFinset ∧
        L'.length + (parts.sum - parts.length) = L.length ∧ L.formPerm * f⁻¹ = L'.formPerm
  | [], L, hL_nd, _, _ =>
    ⟨1, L, hL_nd, by simp, by simp, Finset.Subset.rfl, by simp, by simp⟩
  | p :: parts', L, hL_nd, hparts, hsum => by
    have hp2 : 2 ≤ p := hparts p List.mem_cons_self
    have hparts' : ∀ q ∈ parts', 2 ≤ q := fun q hq ↦ hparts q (List.mem_cons_of_mem _ hq)
    have hsum_cons : p + parts'.sum ≤ L.length := by simpa [List.sum_cons] using hsum
    let B : List α := L.take p
    let rest : List α := L.drop p
    have hL_eq : B ++ rest = L := List.take_append_drop p L
    have hB_len : B.length = p := List.length_take_of_le (by omega)
    have hrest_len : rest.length = L.length - p := List.length_drop
    obtain ⟨y, t, hB_eq⟩ := List.exists_cons_of_ne_nil (by
      intro h; rw [h, List.length_nil] at hB_len; omega : B ≠ [])
    have hBR_nd : ((y :: t) ++ rest).Nodup := by rwa [← hB_eq, hL_eq]
    have hnd_app := List.nodup_append.mp (hL_eq.symm ▸ hL_nd)
    have hBR_disj : ∀ a ∈ B, a ∉ rest := fun a ha hr ↦ hnd_app.2.2 a ha a hr rfl
    have hy_mem_B : y ∈ B := by rw [hB_eq]; exact List.mem_cons_self
    have hy_notMem_rest : y ∉ rest := hBR_disj y hy_mem_B
    let L₁ : List α := rest ++ [y]
    have hL₁_nd : L₁.Nodup := List.nodup_append.mpr
      ⟨hnd_app.2.1, List.nodup_singleton y, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact fun h ↦ hy_notMem_rest (h ▸ ha)⟩
    have hL₁_len : L₁.length = rest.length + 1 := by simp [L₁]
    obtain ⟨f', L', hL'_nd, hf'_ct, hf'_supp, hL'_sub, hL'_len, hL₁_eq⟩ :=
      peel_list_formPerm parts' L₁ hL₁_nd hparts' (by omega)
    have hL₁_take : L₁.take parts'.sum = rest.take parts'.sum :=
      List.take_append_of_le_length (by omega)
    have hB_form_supp : B.formPerm.support = B.toFinset :=
      List.support_formPerm_of_nodup B hnd_app.1 fun x hx ↦ by
        rw [hx, List.length_singleton] at hB_len; omega
    have hB_ct : B.formPerm.cycleType = {p} := by
      rw [(List.isCycle_formPerm hnd_app.1 (by omega)).cycleType, hB_form_supp,
        List.toFinset_card_of_nodup hnd_app.1, hB_len]
    have hdisj : Disjoint f' B.formPerm := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, hB_form_supp, Finset.disjoint_left]
      intro a ha_f ha_B
      exact hBR_disj a (List.mem_toFinset.mp ha_B)
        (List.mem_of_mem_take (List.mem_toFinset.mp (hL₁_take ▸ hf'_supp ha_f)))
    refine ⟨f' * B.formPerm, L', hL'_nd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdisj.cycleType_mul, hf'_ct, hB_ct, add_comm]; rfl
    · intro a ha
      have ha_union : a ∈ f'.support ∪ B.formPerm.support :=
        Equiv.Perm.support_mul_le f' B.formPerm ha
      rw [Finset.mem_union, hB_form_supp] at ha_union
      have htake_eq : L.take (p :: parts').sum = B ++ rest.take parts'.sum := by
        rw [List.sum_cons, ← hL_eq, List.take_append, hB_len, List.take_of_length_le (by omega),
          Nat.add_sub_cancel_left]
      rw [htake_eq, List.toFinset_append, Finset.mem_union]
      exact ha_union.elim (fun h ↦ Or.inr (hL₁_take ▸ hf'_supp h)) Or.inl
    · intro a ha
      rw [List.mem_toFinset, ← hL_eq, List.mem_append]
      rcases List.mem_append.mp (List.mem_toFinset.mp (hL'_sub ha)) with har | hay
      · exact Or.inr har
      · rw [List.mem_singleton.mp hay]; exact Or.inl hy_mem_B
    · have hle' : parts'.length ≤ parts'.sum := by
        have h1 : ∀ q ∈ (parts' : Multiset ℕ), 1 ≤ q := fun q hq ↦ by
          have := hparts' q (Multiset.mem_coe.mp hq); omega
        simpa [cycleCount_def, supportSize_def] using cycleCount_le_supportSize_of_one_le h1
      simp only [List.sum_cons, List.length_cons]; omega
    · have hrot : (y :: rest).formPerm = L₁.formPerm := by
        have hyr_nd : (y :: rest).Nodup := List.nodup_cons.mpr ⟨hy_notMem_rest, hnd_app.2.1⟩
        simpa [L₁, List.rotate_cons_succ] using (List.formPerm_rotate_one (y :: rest) hyr_nd).symm
      have hsplit : L.formPerm = L₁.formPerm * B.formPerm := by
        rw [← hrot, ← hL_eq, hB_eq]; exact formPerm_append_eq_mul t y rest hBR_nd
      rw [mul_inv_rev, hsplit, mul_assoc, ← mul_assoc B.formPerm, mul_inv_cancel, one_mul, hL₁_eq]

/-- Peeling a nontrivial cycle type `lam` from a single cycle `c` of `g` of length at least
`supportSize lam`: there exists a generator `f ∈ cycleClass lam n` supported in `c.support` that
preserves all other cycle factors of `g`, replaces `c` in `g.cycleType` by a cycle of length
`#c.support - cycleTypeDefect lam` (or drops it when that length is `1`), and increases the number
of fixed points by at least `cycleTypeDefect lam`. -/
theorem long_cycle_peeling {lam : Multiset ℕ} {n : ℕ}
    (hlam : IsNontrivialCycleType lam) (g : Equiv.Perm (Fin n))
    {c : Equiv.Perm (Fin n)} (hc_mem : c ∈ g.cycleFactorsFinset)
    (hc_len : supportSize lam ≤ #c.support) :
    ∃ f ∈ cycleClass lam n, f.support ⊆ c.support ∧
      (∀ c' ∈ g.cycleFactorsFinset, c' ≠ c → c' ∈ (g * f⁻¹).cycleFactorsFinset) ∧
      ((g * f⁻¹).cycleType =
        if 2 ≤ #c.support - cycleTypeDefect lam
        then g.cycleType.erase #c.support + {#c.support - cycleTypeDefect lam}
        else g.cycleType.erase #c.support) ∧
      Fintype.card (Function.fixedPoints g) + cycleTypeDefect lam ≤
        Fintype.card (Function.fixedPoints (g * f⁻¹)) := by
  have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
  obtain ⟨x, hx_move, _⟩ := id hc_cyc
  let L : List (Fin n) := c.toList x
  have hL_nd : L.Nodup := Equiv.Perm.nodup_toList c x
  have hc_cycOf : c.cycleOf x = c := hc_cyc.cycleOf_eq hx_move
  have hL_form : L.formPerm = c := by dsimp only [L]; rw [Equiv.Perm.formPerm_toList, hc_cycOf]
  have hL_len : L.length = #c.support := by dsimp only [L]; rw [Equiv.Perm.length_toList, hc_cycOf]
  have hL_finset : L.toFinset = c.support := by
    rw [← hL_form]
    refine (List.support_formPerm_of_nodup L hL_nd fun a ha ↦ ?_).symm
    have h2 : 2 ≤ #c.support := hc_cyc.two_le_card_support
    rw [← hL_len, ha, List.length_singleton] at h2; omega
  let parts : List ℕ := lam.toList
  have hparts_coe : (parts : Multiset ℕ) = lam := Multiset.coe_toList lam
  have hparts_ge : ∀ p ∈ parts, 2 ≤ p := fun p hp ↦
    ((isNontrivialCycleType_iff lam).mp hlam).2 p
      (by rw [← hparts_coe]; exact Multiset.mem_coe.mpr hp)
  have hparts_sum : parts.sum = supportSize lam := by
    rw [supportSize_def, ← hparts_coe, Multiset.sum_coe]
  have hparts_len : parts.length = cycleCount lam := by
    rw [cycleCount_def, ← hparts_coe, Multiset.coe_card]
  have hparts_def : parts.sum - parts.length = cycleTypeDefect lam := by
    rw [hparts_sum, hparts_len, supportSize_def, cycleCount_def, cycleTypeDefect_def]
  obtain ⟨f, L', hL'_nd, hf_ct, hf_supp_take, hL'_sub, hL'_len, hcf⟩ :=
    peel_list_formPerm parts L hL_nd hparts_ge (by omega)
  rw [hparts_coe] at hf_ct
  rw [hparts_def, hL_len] at hL'_len
  rw [hL_form] at hcf
  have hf_supp : f.support ⊆ c.support := fun a ha ↦ by
    rw [← hL_finset, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp (hf_supp_take ha))
  let r : Perm (Fin n) := g * c⁻¹
  have hr_disj_c : Disjoint r c := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc_mem
  have hr_disj_L' : Disjoint r L'.formPerm := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support] at hr_disj_c ⊢
    exact hr_disj_c.mono_right fun a ha ↦ hL_finset ▸ hL'_sub (List.support_formPerm_le L' ha)
  have hgf_eq : g * f⁻¹ = r * L'.formPerm := by
    calc g * f⁻¹ = (g * c⁻¹) * (c * f⁻¹) := by group
      _ = r * L'.formPerm := by rw [hcf]
  have hr_ct : r.cycleType = g.cycleType.erase #c.support := by
    dsimp only [r]
    rw [Equiv.Perm.cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub hc_mem, hc_cyc.cycleType,
      Multiset.sub_singleton]
  have hgf_ct : (g * f⁻¹).cycleType =
      if 2 ≤ #c.support - cycleTypeDefect lam
      then g.cycleType.erase #c.support + {#c.support - cycleTypeDefect lam}
      else g.cycleType.erase #c.support := by
    rw [hgf_eq, hr_disj_L'.cycleType_mul, hr_ct]
    have hL'_eq_sub : L'.length = #c.support - cycleTypeDefect lam := by omega
    split_ifs with h2
    · have hL'_fs : L'.formPerm.support = L'.toFinset :=
        List.support_formPerm_of_nodup L' hL'_nd fun a ha ↦ by
          rw [ha, List.length_singleton] at hL'_eq_sub; omega
      rw [(List.isCycle_formPerm hL'_nd (by omega)).cycleType, hL'_fs,
        List.toFinset_card_of_nodup hL'_nd, hL'_eq_sub]
    · have hL'_one : L'.formPerm = 1 := (List.formPerm_eq_one_iff L' hL'_nd).mpr (by omega)
      rw [hL'_one, Equiv.Perm.cycleType_one, add_zero]
  refine ⟨f, mem_cycleClass_iff.mpr hf_ct, hf_supp, ?_, hgf_ct, ?_⟩
  · intro c' hc' hne
    rw [hgf_eq, hr_disj_L'.cycleFactorsFinset_mul_eq_union, Finset.mem_union]
    left
    dsimp only [r]
    rw [Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hc_mem, Finset.mem_sdiff,
      Finset.mem_singleton]
    exact ⟨hc', hne⟩
  · rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.card_fixedPoints, Fintype.card_fin]
    have hc_in_ct : #c.support ∈ g.cycleType := by
      have hle := Equiv.Perm.cycleType_le_of_mem_cycleFactorsFinset hc_mem
      rwa [hc_cyc.cycleType, Multiset.singleton_le] at hle
    have hsum_erase : #c.support + (g.cycleType.erase #c.support).sum = g.cycleType.sum := by
      conv_rhs => rw [← Multiset.cons_erase hc_in_ct]
      rw [Multiset.sum_cons]
    have hsum_le : g.cycleType.sum ≤ n := by
      simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le g
    have hd_le_c : cycleTypeDefect lam ≤ #c.support := by
      rw [cycleTypeDefect_def, ← supportSize_def]; omega
    have hsum_new : (g * f⁻¹).cycleType.sum + cycleTypeDefect lam ≤ g.cycleType.sum := by
      rw [hgf_ct]
      split_ifs with h2
      · rw [Multiset.sum_add, Multiset.sum_singleton]; omega
      · omega
    omega

end LongCyclePeeling

/-! ### 2. Multi-Step Peeling and Cycle-Length Accounting -/

section ConsecutivePeeling

/-- Number of consecutive peeling steps `ν(ℓ) = 1 + ⌊(ℓ - b) / d⌋` applicable to a cycle of length
`ℓ ≥ b` (and `0` when `ℓ < b`). -/
def peelCount (b d ℓ : ℕ) : ℕ :=
  if b ≤ ℓ then 1 + (ℓ - b) / d else 0

/-- Unfolding lemma for `peelCount`. -/
theorem peelCount_def (b d ℓ : ℕ) :
    peelCount b d ℓ = if b ≤ ℓ then 1 + (ℓ - b) / d else 0 :=
  by rfl

/-- Cycles strictly shorter than the threshold `b` admit zero peeling steps. -/
@[simp]
theorem peelCount_of_lt {b d ℓ : ℕ} (h : ℓ < b) : peelCount b d ℓ = 0 := by
  rw [peelCount_def, ite_eq_right_iff]; omega

/-- Cycles of length at least `b` admit `1 + (ℓ - b) / d` peeling steps. -/
@[simp]
theorem peelCount_of_le {b d ℓ : ℕ} (h : b ≤ ℓ) : peelCount b d ℓ = 1 + (ℓ - b) / d := by
  rw [peelCount_def, ite_eq_left_iff]; intro h'; exact absurd h h'

/-- A cycle admits a positive number of peeling steps iff its length is at least `b`. -/
theorem peelCount_pos_iff {b d ℓ : ℕ} : 0 < peelCount b d ℓ ↔ b ≤ ℓ := by
  rw [peelCount_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Nat.add_pos_left Nat.one_pos _⟩
  · exact ⟨fun h0 ↦ by omega, fun hb ↦ absurd hb h⟩

/-- Shortening a long cycle of length `ℓ ≥ b` by `d > 0` decreases `peelCount b d` by `1`
(requiring `0 < b` to rule out truncated-subtraction degeneracy at `b = ℓ = 0`). -/
theorem peelCount_sub_eq {b d ℓ : ℕ} (hb : 0 < b) (hd : 0 < d) (hℓ : b ≤ ℓ) :
    peelCount b d (ℓ - d) + 1 = peelCount b d ℓ := by
  rw [peelCount_of_le hℓ]
  by_cases hsub : b ≤ ℓ - d
  · rw [peelCount_of_le hsub, show ℓ - d - b = ℓ - b - d by omega,
      Nat.div_eq_sub_div hd (by omega : d ≤ ℓ - b), add_assoc]
  · rw [peelCount_of_lt (by omega), Nat.div_eq_of_lt (by omega : ℓ - b < d)]

/-- Total available long-cycle peeling steps `Q_long(g) = ∑ c, peelCount b d #c.support`. -/
def totalPeelCount (b d : ℕ) {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  ∑ c ∈ g.cycleFactorsFinset, peelCount b d #c.support

/-- Unfolding lemma for `totalPeelCount`. -/
theorem totalPeelCount_def (b d : ℕ) {n : ℕ} (g : Equiv.Perm (Fin n)) :
    totalPeelCount b d g = ∑ c ∈ g.cycleFactorsFinset, peelCount b d #c.support :=
  by rfl

/-- Express `totalPeelCount b d g` as a sum mapped over `g.cycleType`. -/
theorem totalPeelCount_eq_multiset_sum (b d : ℕ) {n : ℕ} (g : Equiv.Perm (Fin n)) :
    totalPeelCount b d g = (g.cycleType.map (peelCount b d)).sum := by
  rw [totalPeelCount_def, Equiv.Perm.cycleType_def, Multiset.map_map]; rfl

/-- Iterated long-cycle peeling: whenever `T ≤ totalPeelCount b_thresh (cycleTypeDefect lam) g`
with `supportSize lam ≤ b_thresh`, there is a list of `T` generators in `cycleClass lam n` whose
inverse product increases the number of fixed points of `g` by at least `T * cycleTypeDefect lam`.
-/
theorem consecutive_long_cycle_peeling {lam : Multiset ℕ} {b_thresh n : ℕ}
    (hlam : IsNontrivialCycleType lam) (hb : supportSize lam ≤ b_thresh)
    (g : Equiv.Perm (Fin n)) (T : ℕ)
    (hT : T ≤ totalPeelCount b_thresh (cycleTypeDefect lam) g) :
    ∃ l : List (Equiv.Perm (Fin n)),
      l.length = T ∧ (∀ f ∈ l, f ∈ cycleClass lam n) ∧
      Fintype.card (Function.fixedPoints g) + T * cycleTypeDefect lam ≤
        Fintype.card (Function.fixedPoints (g * l.prod⁻¹)) := by
  induction T generalizing g with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ T ih =>
    have hpos : 0 < totalPeelCount b_thresh (cycleTypeDefect lam) g := by omega
    rw [totalPeelCount_def] at hpos
    obtain ⟨c, hc_mem, hc_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hcb : b_thresh ≤ #c.support := peelCount_pos_iff.mp (Nat.pos_of_ne_zero hc_pos)
    obtain ⟨f, hf_mem, -, -, hgf_ct, hgf_fp⟩ :=
      long_cycle_peeling hlam g hc_mem (hb.trans hcb)
    have hd_pos : 0 < cycleTypeDefect lam := cycleTypeDefect_pos_of_nontrivial hlam
    have hb2 : 2 ≤ b_thresh := (supportSize_ge_two_of_nontrivial hlam).trans hb
    have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
    have hc_in_ct : #c.support ∈ g.cycleType := by
      have hle := Equiv.Perm.cycleType_le_of_mem_cycleFactorsFinset hc_mem
      rwa [hc_cyc.cycleType, Multiset.singleton_le] at hle
    have htot_g : totalPeelCount b_thresh (cycleTypeDefect lam) g =
        peelCount b_thresh (cycleTypeDefect lam) #c.support +
          ((g.cycleType.erase #c.support).map (peelCount b_thresh (cycleTypeDefect lam))).sum := by
      rw [totalPeelCount_eq_multiset_sum]
      conv_lhs => rw [← Multiset.cons_erase hc_in_ct]
      rw [Multiset.map_cons, Multiset.sum_cons]
    have htot_step : totalPeelCount b_thresh (cycleTypeDefect lam) (g * f⁻¹) + 1 =
        totalPeelCount b_thresh (cycleTypeDefect lam) g := by
      rw [totalPeelCount_eq_multiset_sum, hgf_ct, htot_g]
      have hsub := peelCount_sub_eq (b := b_thresh) (by omega) hd_pos hcb
      split_ifs with h2
      · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          add_assoc, hsub, add_comm]
      · have hzero : peelCount b_thresh (cycleTypeDefect lam)
            (#c.support - cycleTypeDefect lam) = 0 := peelCount_of_lt (by omega)
        rw [hzero, zero_add] at hsub
        rw [← hsub, add_comm]
    obtain ⟨l', hl'_len, hl'_mem, hl'_fp⟩ := ih (g * f⁻¹) (by omega)
    refine ⟨l' ++ [f], by simp [hl'_len], ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hl'_mem x hx'
      · rw [List.mem_singleton.mp hx']; exact hf_mem
    · have hprod : g * (l' ++ [f]).prod⁻¹ = (g * f⁻¹) * l'.prod⁻¹ := by
        rw [List.prod_append, List.prod_singleton, mul_inv_rev, mul_assoc]
      rw [hprod, Nat.succ_mul]; omega

private lemma le_mul_peelCount {b d ℓ : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (hℓ : b ≤ ℓ) :
    ℓ ≤ (d + b - 1) * peelCount b d ℓ := by
  rw [peelCount_of_le hℓ]
  set q := (ℓ - b) / d
  have hdm : d * q + (ℓ - b) % d = ℓ - b := Nat.div_add_mod (ℓ - b) d
  have hmod : (ℓ - b) % d < d := Nat.mod_lt _ hd
  have h1 : ℓ ≤ d * (1 + q) + (b - 1) := by
    have : d * (1 + q) = d + d * q := by ring
    omega
  have h2 : b - 1 ≤ (b - 1) * (1 + q) :=
    Nat.le_mul_of_pos_right (b - 1) (Nat.add_pos_left Nat.one_pos q)
  have h3 : d * (1 + q) + (b - 1) * (1 + q) = (d + b - 1) * (1 + q) := by
    rw [← add_mul, show d + (b - 1) = d + b - 1 by omega]
  omega

/-- The total support of cycles of length at least `b` is bounded by
`(d + b - 1) * totalPeelCount b d g`. -/
theorem sum_long_cycle_lengths_le {b d n : ℕ} (hb : 2 ≤ b) (hd : 0 < d)
    (g : Equiv.Perm (Fin n)) :
    (g.cycleType.filter (b ≤ ·)).sum ≤ (d + b - 1) * totalPeelCount b d g := by
  rw [totalPeelCount_eq_multiset_sum]
  induction g.cycleType using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : b ≤ a
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.sum_cons, Multiset.map_cons,
        Multiset.sum_cons, mul_add]
      exact Nat.add_le_add (le_mul_peelCount hb hd ha) ih
    · rw [Multiset.filter_cons_of_neg s ha, Multiset.map_cons, Multiset.sum_cons, mul_add]
      exact ih.trans (Nat.le_add_left _ _)

/-- Decomposition of the ambient degree `n` into fixed points, short cycles of lengths in
`[2, b)`, and long cycles of length at least `b`. -/
theorem card_eq_fixedPoints_add_short_add_long {b n : ℕ} (hb : 2 ≤ b)
    (g : Equiv.Perm (Fin n)) :
    n = Fintype.card (Function.fixedPoints g) +
      (∑ r ∈ Finset.Ico 2 b, r * g.cycleType.count r) +
      (g.cycleType.filter (b ≤ ·)).sum := by
  let M : ℕ := max b (n + 1)
  have hfp : Fintype.card (Function.fixedPoints g) + g.cycleType.sum = n := by
    rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin]
    exact Nat.sub_add_cancel (by simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le g)
  have hct_sum : g.cycleType.sum = ∑ r ∈ Finset.Ico 2 M, r * g.cycleType.count r := by
    have h1 : g.cycleType.sum = ∑ r ∈ g.cycleType.toFinset, r * g.cycleType.count r := by
      simpa [supportSize_def, cycleLengths_def] using supportSize_eq_sum g.cycleType
    rw [h1]
    refine Finset.sum_subset (fun r hr ↦ ?_) fun r _ hnot ↦ ?_
    · have hr_mem : r ∈ g.cycleType := Multiset.mem_toFinset.mp hr
      have hle_n : r ≤ n := (Equiv.Perm.le_card_support_of_mem_cycleType hr_mem).trans
        (by simpa [Fintype.card_fin] using Finset.card_le_univ g.support)
      exact Finset.mem_Ico.mpr
        ⟨Equiv.Perm.two_le_of_mem_cycleType hr_mem, lt_of_lt_of_le (by omega) (le_max_right _ _)⟩
    · rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot), mul_zero]
  have hsplit : ∑ r ∈ Finset.Ico 2 M, r * g.cycleType.count r =
      (∑ r ∈ Finset.Ico 2 b, r * g.cycleType.count r) +
        ∑ r ∈ Finset.Ico b M, r * g.cycleType.count r := by
    rw [← Finset.Ico_union_Ico_eq_Ico hb (le_max_left b (n + 1)),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 2 b M)]
  let sLong : Multiset ℕ := g.cycleType.filter (b ≤ ·)
  have hlong : sLong.sum = ∑ r ∈ Finset.Ico b M, r * g.cycleType.count r := by
    have h1 : sLong.sum = ∑ r ∈ sLong.toFinset, r * sLong.count r := by
      simpa [supportSize_def, cycleLengths_def] using supportSize_eq_sum sLong
    rw [h1]
    have hsub : sLong.toFinset ⊆ Finset.Ico b M := fun r hr ↦ by
      rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr) with ⟨hrm, hrb⟩
      have hle_n : r ≤ n := (Equiv.Perm.le_card_support_of_mem_cycleType hrm).trans
        (by simpa [Fintype.card_fin] using Finset.card_le_univ g.support)
      exact Finset.mem_Ico.mpr ⟨hrb, lt_of_lt_of_le (by omega) (le_max_right _ _)⟩
    have hcongr : ∑ r ∈ sLong.toFinset, r * sLong.count r =
        ∑ r ∈ sLong.toFinset, r * g.cycleType.count r :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hrb : b ≤ r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
        rw [Multiset.count_filter_of_pos (p := (b ≤ ·)) hrb]
    rw [hcongr]
    refine Finset.sum_subset hsub fun r hr hnot ↦ ?_
    have hzero : sLong.count r = 0 :=
      Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot)
    rw [Multiset.count_filter_of_pos (p := (b ≤ ·)) (Finset.mem_Ico.mp hr).1] at hzero
    rw [hzero, mul_zero]
  dsimp only [sLong] at hlong
  omega

end ConsecutivePeeling

/-! ### 3. Lower-Bound Witnesses, Fixed-Point Reduction, and PORC Stabilization -/

section LowerBoundAndPorc

/-- For every `n ≥ 3`, the alternating group `A_n` contains a permutation of transposition length
at least `n - 2` (an `n`-cycle when `n` is odd, and an `(n - 1)`-cycle when `n` is even). -/
theorem exists_even_perm_large_transpositionLength {n : ℕ} (hn : 3 ≤ n) :
    ∃ g : Equiv.Perm (Fin n),
      g ∈ alternatingGroup (Fin n) ∧ n - 2 ≤ permTranspositionLength g := by
  let k : ℕ := if Even n then n - 1 else n
  have hk_ge : 2 ≤ k := by dsimp only [k]; split_ifs <;> omega
  have hk_le : k ≤ n := by dsimp only [k]; split_ifs <;> omega
  obtain ⟨g, hg⟩ : ∃ g : Perm (Fin n), g.cycleType = {k} := by
    rw [Equiv.Perm.exists_with_cycleType_iff, Fintype.card_fin]
    exact ⟨by simpa using hk_le, fun a ha ↦ by rwa [Multiset.mem_singleton.mp ha]⟩
  refine ⟨g, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hg]
    simp only [Multiset.sum_singleton, Multiset.card_singleton]
    have heven : Even (k + 1) := by
      dsimp only [k]
      split_ifs with h
      · rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      · exact (Nat.not_even_iff_odd.mp h).add_one
    exact heven.neg_one_pow
  · rw [permTranspositionLength_def, hg]
    simp only [Multiset.sum_singleton, Multiset.card_singleton]
    dsimp only [k]; split_ifs <;> omega

/-- Existence of a permutation of cycle type `r^s` inside `H` whenever `2 ≤ r`, `r * s ≤ n`, and
either `H = ⊤` or `H = alternatingGroup (Fin n)` with `(r - 1) * s` even. -/
theorem exists_perm_replicate_mem_subgroup {n r s : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hr : 2 ≤ r) (hrs : r * s ≤ n)
    (hH : H = ⊤ ∨ (H = alternatingGroup (Fin n) ∧ Even ((r - 1) * s))) :
    ∃ g : Equiv.Perm (Fin n), g ∈ H ∧ g.cycleType = Multiset.replicate s r := by
  obtain ⟨g, hg⟩ : ∃ g : Perm (Fin n), g.cycleType = Multiset.replicate s r := by
    rw [Equiv.Perm.exists_with_cycleType_iff, Fintype.card_fin]
    refine ⟨by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]; exact hrs, fun a ha ↦ ?_⟩
    rw [Multiset.eq_of_mem_replicate ha]; exact hr
  refine ⟨g, ?_, hg⟩
  rcases hH with rfl | ⟨rfl, heven⟩
  · exact Subgroup.mem_top g
  · rw [Equiv.Perm.mem_alternatingGroup, sign_eq_of_mem_cycleClass (mem_cycleClass_iff.mpr hg)]
    have hdef : cycleTypeDefect (Multiset.replicate s r) = (r - 1) * s := by
      rw [cycleTypeDefect_def, Multiset.sum_replicate, smul_eq_mul, Multiset.card_replicate,
        Nat.sub_mul, one_mul, mul_comm]
    rw [hdef]; exact heven.neg_one_pow

private lemma list_prod_extendDomain {α β : Type*} {p : β → Prop} [DecidablePred p]
    (e : α ≃ Subtype p) :
    ∀ l : List (Perm α), (l.map (·.extendDomain e)).prod = l.prod.extendDomain e
  | [] => by simp [Equiv.Perm.extendDomain_one]
  | s :: ls => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, list_prod_extendDomain e ls,
      Equiv.Perm.extendDomain_mul]

/-- Fixed-point reduction for unions of conjugacy classes: any element `g` of the subgroup
generated by `unionCycleClass Λ n` having at least `P` fixed points lies in a relabelled copy of
the corresponding subgroup on `n - P` letters, so its word length is at most
`cayleyDiam (unionCycleClass Λ (n - P))`. -/
theorem wordLength_le_cayleyDiam_sub_of_fixedPoints
    {Λ : Finset (Multiset ℕ)} (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    {n P : ℕ} (hP : P ≤ n) (hsub : ∀ lam ∈ Λ, supportSize lam + 1 ≤ n - P)
    (hΛne : Λ.Nonempty) {g : Equiv.Perm (Fin n)}
    (hg : g ∈ Subgroup.closure (unionCycleClass Λ n))
    (hfix : P ≤ Fintype.card (Function.fixedPoints g)) :
    wordLength (unionCycleClass Λ n) ⟨g, hg⟩ ≤ cayleyDiam (unionCycleClass Λ (n - P)) := by
  let fpSet : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ g x = x
  have hfp_card : #fpSet = Fintype.card (Function.fixedPoints g) := by
    rw [Fintype.card_of_subtype fpSet]; intro x; simp [fpSet, Function.IsFixedPt]
  obtain ⟨Sfix, hSfix_sub, hSfix_card⟩ := Finset.exists_subset_card_eq (hfp_card.symm ▸ hfix)
  let U : Finset (Fin n) := Sfixᶜ
  have hU_card : #U = n - P := by
    dsimp only [U]
    have hadd := Finset.card_add_card_compl Sfix
    rw [hSfix_card, Fintype.card_fin] at hadd; omega
  have hfix_not_U : ∀ x : Fin n, x ∉ U → g x = x := fun x hx ↦
    (Finset.mem_filter.mp (hSfix_sub (by simpa [U] using hx))).2
  have hU_inv : ∀ x : Fin n, g x ∈ U ↔ x ∈ U := fun x ↦
    ⟨fun hgx ↦ by by_contra hx; rw [hfix_not_U x hx] at hgx; exact hx hgx,
     fun hx ↦ by by_contra hgx; exact hgx ((g.injective (hfix_not_U (g x) hgx)).symm ▸ hx)⟩
  let e : Fin (n - P) ≃ {x : Fin n // x ∈ U} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hU_card])
  let g' : Perm (Fin (n - P)) := (e.trans (g.subtypePerm hU_inv)).trans e.symm
  have hg'_ext : g'.extendDomain e = g := by
    apply Equiv.ext; intro x
    by_cases hx : x ∈ U
    · rw [Equiv.Perm.extendDomain_apply_subtype g' e hx]
      simp [g', Equiv.Perm.subtypePerm_apply]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype g' e hx]
      exact (hfix_not_U x hx).symm
  have hg'_mem : g' ∈ Subgroup.closure (unionCycleClass Λ (n - P)) := by
    obtain ⟨lam₀, hlam₀⟩ := hΛne
    by_cases hall : ∀ lam ∈ Λ, Even (cycleTypeDefect lam)
    · have hcl_n : Subgroup.closure (unionCycleClass Λ n) = alternatingGroup (Fin n) :=
        closure_unionCycleClass_eq_alternating hΛ hall
          ⟨lam₀, hlam₀, by have := hsub lam₀ hlam₀; omega⟩
      have hcl_sub : Subgroup.closure (unionCycleClass Λ (n - P)) =
          alternatingGroup (Fin (n - P)) :=
        closure_unionCycleClass_eq_alternating hΛ hall ⟨lam₀, hlam₀, hsub lam₀ hlam₀⟩
      rw [hcl_sub, Equiv.Perm.mem_alternatingGroup]
      rw [hcl_n, Equiv.Perm.mem_alternatingGroup] at hg
      rw [← Equiv.Perm.sign_extendDomain g' e, hg'_ext]
      exact hg
    · push Not at hall
      obtain ⟨lam', hlam', hnot_even⟩ := hall
      have hcl_sub : Subgroup.closure (unionCycleClass Λ (n - P)) = ⊤ :=
        closure_unionCycleClass_eq_top hΛ ⟨lam₀, hlam₀, hsub lam₀ hlam₀⟩
          ⟨lam', hlam', hnot_even, by have := hsub lam' hlam'; omega⟩
      rw [hcl_sub]; exact Subgroup.mem_top g'
  obtain ⟨l, hl_mem, hl_prod, hl_len⟩ :=
    (wordLength_le_iff_exists_list (fun _ hs ↦ inv_mem_unionCycleClass hs) ⟨g', hg'_mem⟩ _).mp
      (wordLength_le_cayleyDiam (unionCycleClass Λ (n - P)) ⟨g', hg'_mem⟩)
  refine (wordLength_le_iff_exists_list (fun _ hs ↦ inv_mem_unionCycleClass hs)
    ⟨g, hg⟩ _).mpr ⟨l.map (·.extendDomain e), ?_, ?_, by simpa using hl_len⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨lam, hlam_mem, hct⟩ := mem_unionCycleClass_iff.mp (hl_mem t ht)
    exact mem_unionCycleClass_iff.mpr
      ⟨lam, hlam_mem, by rw [Equiv.Perm.cycleType_extendDomain, hct]⟩
  · rw [list_prod_extendDomain, hl_prod, hg'_ext]

/-- Fixed-point reduction specialized to a single conjugacy class `cycleClass lam n`. -/
theorem wordLength_cycleClass_le_cayleyDiam_sub_of_fixedPoints
    {lam : Multiset ℕ} (hlam : IsNontrivialCycleType lam)
    {n P : ℕ} (hP : P ≤ n) (hsub : supportSize lam + 1 ≤ n - P)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ Subgroup.closure (cycleClass lam n))
    (hfix : P ≤ Fintype.card (Function.fixedPoints g)) :
    wordLength (cycleClass lam n) ⟨g, hg⟩ ≤ cayleyDiam (cycleClass lam (n - P)) := by
  have hset : ∀ m : ℕ, unionCycleClass {lam} m = cycleClass lam m := fun m ↦ by
    ext σ; simp [mem_unionCycleClass_iff, mem_cycleClass_iff]
  have hwl : ∀ {S T : Set (Perm (Fin n))} (hST : S = T) (hS : g ∈ Subgroup.closure S),
      wordLength S ⟨g, hS⟩ = wordLength T ⟨g, hST ▸ hS⟩ := by
    rintro S _ rfl _; rfl
  have hg' : g ∈ Subgroup.closure (unionCycleClass {lam} n) := (hset n).symm ▸ hg
  have hres := wordLength_le_cayleyDiam_sub_of_fixedPoints (Λ := {lam})
    (fun l hl ↦ by rw [Finset.mem_singleton.mp hl]; exact hlam)
    hP (fun l hl ↦ by rw [Finset.mem_singleton.mp hl]; exact hsub)
    (Finset.singleton_nonempty lam) hg' hfix
  rw [hwl (hset n) hg', hset (n - P)] at hres
  exact hres

/-- An integer-valued sequence that is eventually non-increasing and bounded below is eventually
constant. -/
theorem eventually_constant_of_antitone_bddBelow {f : ℕ → ℤ} {k₀ : ℕ} {B : ℤ}
    (hanti : ∀ k, k₀ ≤ k → f (k + 1) ≤ f k) (hbdd : ∀ k, k₀ ≤ k → B ≤ f k) :
    ∃ k₁, ∀ k, k₁ ≤ k → f k = f k₁ := by
  classical
  have hanti_le : ∀ a b, k₀ ≤ a → a ≤ b → f b ≤ f a := by
    intro a b ha hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction m with
    | zero => simp
    | succ m ih => exact (hanti (a + m) (by omega)).trans ih
  have hex : ∃ m : ℕ, ∃ k, k₀ ≤ k ∧ f k = B + (m : ℤ) := by
    have h0 := hbdd k₀ le_rfl
    exact ⟨(f k₀ - B).toNat, k₀, le_rfl, by omega⟩
  let m₀ : ℕ := Nat.find hex
  obtain ⟨k₁, hk₁_ge, hk₁_eq⟩ := Nat.find_spec hex
  refine ⟨k₁, fun k hk ↦ ?_⟩
  have hk_ge : k₀ ≤ k := hk₁_ge.trans hk
  have hle1 : f k ≤ f k₁ := hanti_le k₁ k hk₁_ge hk
  have hgeB : B ≤ f k := hbdd k hk_ge
  let m : ℕ := (f k - B).toNat
  have hm_ge : m₀ ≤ m := Nat.find_min' hex ⟨k, hk_ge, by omega⟩
  omega

/-- PORC stabilization criterion: if `D : ℕ → ℕ` satisfies the eventual upper recurrence
`D n ≤ D (n - P) + q` with `q / P = α` and the eventual affine lower bound `α * n - γ ≤ D n`,
then `D` is eventually affine PORC with slope `α`. -/
theorem eventuallyAffinePorcWithSlope_of_recurrence_and_lower_bound
    {D : ℕ → ℕ} {P q N₀ N₁ : ℕ} {α γ : ℚ}
    (hP : 0 < P) (hq : 0 < q) (hslope : (q : ℚ) / (P : ℚ) = α)
    (hupper : ∀ n, N₀ ≤ n → P ≤ n → D n ≤ D (n - P) + q)
    (hlower : ∀ n, N₁ ≤ n → α * (n : ℚ) - γ ≤ (D n : ℚ)) :
    EventuallyAffinePorcWithSlope D α := by
  let F : Fin P → ℕ → ℤ := fun u k ↦ (D (u.val + k * P) : ℤ) - (k : ℤ) * (q : ℤ)
  have hPne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hα_nonneg : (0 : ℚ) ≤ α := by rw [← hslope]; positivity
  have hconst : ∀ u : Fin P, ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → F u k = F u k₁ := fun u ↦ by
    refine eventually_constant_of_antitone_bddBelow (k₀ := max N₀ N₁) (B := ⌊-γ⌋) ?_ ?_
    · intro k hk
      have hk_mul : k ≤ k * P := Nat.le_mul_of_pos_right k hP
      have hge₀ : N₀ ≤ u.val + (k + 1) * P := by
        have : N₀ ≤ k := le_trans (le_max_left _ _) hk
        have : k * P ≤ (k + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ k)
        omega
      have hstep := hupper (u.val + (k + 1) * P) hge₀ (by rw [Nat.add_mul, one_mul]; omega)
      rw [show u.val + (k + 1) * P - P = u.val + k * P by rw [Nat.add_mul, one_mul]; omega]
        at hstep
      dsimp only [F]; push_cast
      linarith [Nat.cast_le (α := ℤ).mpr hstep]
    · intro k hk
      have hk_mul : k ≤ k * P := Nat.le_mul_of_pos_right k hP
      have hlow := hlower (u.val + k * P)
        (by have : N₁ ≤ k := le_trans (le_max_right _ _) hk; omega)
      have hcast_eq : α * ((u.val + k * P : ℕ) : ℚ) =
          α * (u.val : ℚ) + (k : ℚ) * (q : ℚ) := by
        push_cast; rw [← hslope]; field_simp [hPne]
      have hB_le : ((⌊-γ⌋ : ℤ) : ℚ) ≤ -γ := Int.floor_le (-γ)
      have hu_nonneg : (0 : ℚ) ≤ α * (u.val : ℚ) := mul_nonneg hα_nonneg (Nat.cast_nonneg _)
      exact Int.cast_le.mp (show ((⌊-γ⌋ : ℤ) : ℚ) ≤ (F u k : ℚ) by
        dsimp only [F]; push_cast; linarith)
  choose K hK using hconst
  let Kmax : ℕ := Finset.univ.sup K
  refine eventuallyAffinePorcWithSlope_of_ge (N := P * Kmax) hP hq hslope fun n hn ↦ ?_
  let u : Fin P := ⟨n % P, Nat.mod_lt n hP⟩
  let k : ℕ := n / P
  have hn_eq : u.val + k * P = n := by
    dsimp only [u, k]; rw [mul_comm, Nat.mod_add_div]
  have hk_ge : Kmax ≤ k := by
    by_contra hlt
    have h1 : (k + 1) * P ≤ Kmax * P := Nat.mul_le_mul_right P (by omega)
    have hu_lt : u.val < P := u.isLt
    rw [Nat.add_mul, one_mul] at h1
    rw [mul_comm P Kmax] at hn
    omega
  have hKu_le : K u ≤ k := (Finset.le_sup (f := K) (Finset.mem_univ u)).trans hk_ge
  have hEq : F u (k + 1) = F u k :=
    (hK u (k + 1) (hKu_le.trans (Nat.le_succ k))).trans (hK u k hKu_le).symm
  have hnp_eq : u.val + (k + 1) * P = n + P := by
    rw [Nat.add_mul, one_mul, ← add_assoc, hn_eq]
  dsimp only [F] at hEq
  rw [hnp_eq, hn_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hEq
  omega

end LowerBoundAndPorc

end Papers.arxiv_2610_08385
