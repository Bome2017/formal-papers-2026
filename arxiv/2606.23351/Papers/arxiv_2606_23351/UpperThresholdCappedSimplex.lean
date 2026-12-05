module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23351.Preliminary

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extreme Points of the Monotone Capped Simplex (Claim 3.7)

Formalization of Claim 3.7 (`\label{lem:capped-simplex}`, `\eqref{eq:PsA-extreme-form}`) and convex
maximization on the monotone capped simplex $P_{s, A}(z)$ in Section 3.3 of `arXiv:2606.23351`
(*Fixed-density profiles for the semi-induced 4-vertex star* by Jinghua Deng and Jianfeng Hou)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.cappedSimplex`, `mem_cappedSimplex_iff`: monotone capped simplex
  $P_{s, A}(z)$.
* `Papers.arxiv_2606_23351.IsThreeBlockExtreme`, `isThreeBlockExtreme_iff`,
  `sum_of_isThreeBlockExtreme`: three-block extreme vectors
  $(z, \dots, z, h, \dots, h, 0, \dots, 0)$ and exact coordinate-sum identity.
* `Papers.arxiv_2606_23351.cappedSimplex_not_midpoint_iff`: characterization of non-midpoint
  vectors in $P_{s, A}(z)$ as three-block vectors (Claim 3.7).
* `Papers.arxiv_2606_23351.exists_isThreeBlockExtreme_maximizer`: every continuous convex
  function on a nonempty monotone capped simplex $P_{s, A}(z)$ attains its maximum at a
  three-block extreme point.

## Source correspondence

* `main.tex`:
  * Section 3.3, Claim 3.7 (`\label{lem:capped-simplex}`, `\eqref{eq:PsA-extreme-form}`,
    lines 1177--1235, 1305--1317).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

/-! ### 1. Monotone Capped Simplex and Three-Block Extreme Points -/

/-- Monotone capped simplex
$P_{s, A}(z) = \{\mathbf{u} \in \mathbb{R}^s : 0 \le u_i \le z,\ u_0 \ge \dots \ge u_{s-1},\
\sum_i u_i = A\}$. -/
def cappedSimplex (s : ℕ) (z A : ℝ) : Set (Fin s → ℝ) :=
  {u : Fin s → ℝ | (∀ i : Fin s, 0 ≤ u i ∧ u i ≤ z) ∧ Antitone u ∧ ∑ i : Fin s, u i = A}

theorem cappedSimplex_def (s : ℕ) (z A : ℝ) :
    cappedSimplex s z A =
      {u : Fin s → ℝ | (∀ i : Fin s, 0 ≤ u i ∧ u i ≤ z) ∧ Antitone u ∧ ∑ i : Fin s, u i = A} := by
  rfl

@[simp, grind =]
theorem mem_cappedSimplex_iff {s : ℕ} {z A : ℝ} {u : Fin s → ℝ} :
    u ∈ cappedSimplex s z A ↔
      (∀ i : Fin s, 0 ≤ u i ∧ u i ≤ z) ∧ Antitone u ∧ ∑ i : Fin s, u i = A := Iff.rfl

/-- Three-block form $(z, \dots, z, h, \dots, h, 0, \dots, 0)$ with $0 \le a \le b \le s$ and
$0 \le h \le z$ (`\eqref{eq:PsA-extreme-form}`). -/
def IsThreeBlockExtreme (s : ℕ) (z : ℝ) (u : Fin s → ℝ) : Prop :=
  ∃ a b : ℕ, ∃ h : ℝ,
    a ≤ b ∧ b ≤ s ∧ 0 ≤ h ∧ h ≤ z ∧
    ∀ i : Fin s,
      (i.1 < a → u i = z) ∧
      (a ≤ i.1 → i.1 < b → u i = h) ∧
      (b ≤ i.1 → u i = 0)

@[simp, grind =]
theorem isThreeBlockExtreme_iff {s : ℕ} {z : ℝ} {u : Fin s → ℝ} :
    IsThreeBlockExtreme s z u ↔
      ∃ a b : ℕ, ∃ h : ℝ,
        a ≤ b ∧ b ≤ s ∧ 0 ≤ h ∧ h ≤ z ∧
        ∀ i : Fin s,
          (i.1 < a → u i = z) ∧
          (a ≤ i.1 → i.1 < b → u i = h) ∧
          (b ≤ i.1 → u i = 0) := Iff.rfl

private lemma card_filter_val_lt (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter (fun q : Fin m ↦ q.1 < k)).card = k := by
  have heq : (Finset.univ.filter (fun q : Fin m ↦ q.1 < k)).image Fin.val = Finset.range k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨q, hq, hx⟩ ↦ hx ▸ hq, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private lemma downward_closed_fin_eq_lt {m : ℕ} (Q : Finset (Fin m))
    (hdown : ∀ ⦃q₁ q₂ : Fin m⦄, q₁ ≤ q₂ → q₂ ∈ Q → q₁ ∈ Q) :
    ∀ q : Fin m, q ∈ Q ↔ q.1 < Q.card := by
  by_cases hQ : Q.Nonempty
  · let qmax := Q.max' hQ
    have hqm_mem : qmax ∈ Q := Finset.max'_mem Q hQ
    have hqm_lt : qmax.1 < m := qmax.isLt
    have hmem_iff : ∀ q : Fin m, q ∈ Q ↔ q.1 < qmax.1 + 1 := by
      intro q
      refine ⟨fun hq ↦ Nat.lt_succ_of_le (Finset.le_max' Q q hq), fun hq ↦ ?_⟩
      exact hdown (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hq)) hqm_mem
    have hQ_eq : Q = Finset.univ.filter (fun q : Fin m ↦ q.1 < qmax.1 + 1) := by
      ext q; simp [hmem_iff]
    have hcard : Q.card = qmax.1 + 1 := by
      rw [hQ_eq]; exact card_filter_val_lt m (qmax.1 + 1) (by omega)
    intro q
    rw [hcard, hmem_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    subst hQ; simp

/-- Coordinate sum $\sum_i u_i = a z + (b - a) h$ for a three-block vector
$(z, \dots, z, h, \dots, h, 0, \dots, 0)$. -/
theorem sum_of_isThreeBlockExtreme {s a b : ℕ} {z h : ℝ} {u : Fin s → ℝ}
    (hab : a ≤ b) (hbs : b ≤ s)
    (hu : ∀ i : Fin s,
      (i.1 < a → u i = z) ∧ (a ≤ i.1 → i.1 < b → u i = h) ∧ (b ≤ i.1 → u i = 0)) :
    ∑ i : Fin s, u i = (a : ℝ) * z + ((b - a : ℕ) : ℝ) * h := by
  have hpoint : ∀ i : Fin s,
      u i = (if i.1 < a then z else 0) + (if a ≤ i.1 ∧ i.1 < b then h else 0) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hu i
    by_cases hia : i.1 < a
    · have hnot : ¬ (a ≤ i.1 ∧ i.1 < b) := by omega
      simp [hia, hnot, h1 hia]
    · by_cases hib : i.1 < b
      · have hge : a ≤ i.1 := by omega
        simp [hia, hge, hib, h2 hge hib]
      · have hgeb : b ≤ i.1 := by omega
        simp [hia, hib, h3 hgeb]
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [card_filter_val_lt s a (hab.trans hbs)]
  congr 2
  have hcard_mid :
      (Finset.univ.filter (fun i : Fin s ↦ a ≤ i.1 ∧ i.1 < b)).card = b - a := by
    have heq : (Finset.univ.filter (fun i : Fin s ↦ a ≤ i.1 ∧ i.1 < b)).image Fin.val =
        Finset.Ico a b := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, hk⟩ ↦ hk ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk.2 hbs⟩, hk, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]
  rw [hcard_mid]

/-! ### 2. Claim 3.7 and Convex Maximization on $P_{s, A}(z)$ -/

/-- **Claim 3.7**: for $z \ge 0$ and
$\mathbf{u} \in P_{s, A}(z)$, $\mathbf{u}$ has no representation $2\mathbf{u} = \mathbf{x} +
\mathbf{y}$ by distinct $\mathbf{x}, \mathbf{y} \in P_{s, A}(z)$ if and only if $\mathbf{u}$ has
the three-block form $(z, \dots, z, h, \dots, h, 0, \dots, 0)$. -/
theorem cappedSimplex_not_midpoint_iff {s : ℕ} {z A : ℝ} (hz : 0 ≤ z) {u : Fin s → ℝ}
    (hu : u ∈ cappedSimplex s z A) :
    (¬ ∃ x ∈ cappedSimplex s z A, ∃ y ∈ cappedSimplex s z A,
        x ≠ y ∧ ∀ i : Fin s, 2 * u i = x i + y i) ↔
      IsThreeBlockExtreme s z u := by
  classical
  rw [mem_cappedSimplex_iff] at hu
  obtain ⟨hbds, hanti, hsum⟩ := hu
  constructor
  · intro hno_mid
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · refine ⟨0, 0, 0, le_rfl, Nat.zero_le s, le_rfl, le_rfl, fun i ↦ ?_⟩
      have hui0 : u i = 0 := le_antisymm (hbds i).2 (hbds i).1
      exact ⟨fun h ↦ by omega, fun _ h ↦ by omega, fun _ ↦ hui0⟩
    · let Qa := Finset.univ.filter (fun i : Fin s ↦ u i = z)
      let Qb := Finset.univ.filter (fun i : Fin s ↦ 0 < u i)
      let a := Qa.card
      let b := Qb.card
      have hQa_down : ∀ ⦃i₁ i₂ : Fin s⦄, i₁ ≤ i₂ → i₂ ∈ Qa → i₁ ∈ Qa := by
        intro i₁ i₂ hij hi₂
        simp only [Qa, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂ ⊢
        exact le_antisymm (hbds i₁).2 (hi₂ ▸ hanti hij)
      have hQb_down : ∀ ⦃i₁ i₂ : Fin s⦄, i₁ ≤ i₂ → i₂ ∈ Qb → i₁ ∈ Qb := by
        intro i₁ i₂ hij hi₂
        simp only [Qb, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂ ⊢
        exact lt_of_lt_of_le hi₂ (hanti hij)
      have ha_iff : ∀ i : Fin s, u i = z ↔ i.1 < a :=
        fun i ↦ by simpa [Qa, a] using downward_closed_fin_eq_lt Qa hQa_down i
      have hb_iff : ∀ i : Fin s, 0 < u i ↔ i.1 < b :=
        fun i ↦ by simpa [Qb, b] using downward_closed_fin_eq_lt Qb hQb_down i
      have hab : a ≤ b := Finset.card_le_card fun i hi ↦ by
        simp only [Qa, Qb, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
      have hbs : b ≤ s := (Finset.card_le_univ Qb).trans (by simp)
      rcases eq_or_lt_of_le hab with heq_ab | hlt_ab
      · refine ⟨a, b, 0, hab, hbs, le_rfl, hz_pos.le, fun i ↦ ?_⟩
        refine ⟨fun hia ↦ (ha_iff i).mpr hia, fun hge hlt ↦ by omega, fun hgeb ↦ ?_⟩
        have hn : ¬ 0 < u i := mt (hb_iff i).mp (by omega)
        linarith [(hbds i).1]
      · let i_lo : Fin s := ⟨a, lt_of_lt_of_le hlt_ab hbs⟩
        let i_hi : Fin s := ⟨b - 1, by omega⟩
        have hlo_ge_hi : u i_hi ≤ u i_lo := hanti (Fin.mk_le_mk.mpr (by omega))
        rcases eq_or_lt_of_le hlo_ge_hi with hconst | hstrict
        · refine ⟨a, b, u i_lo, hab, hbs, (hbds i_lo).1, (hbds i_lo).2, fun i ↦ ?_⟩
          refine ⟨fun hia ↦ (ha_iff i).mpr hia, fun hge hlt ↦ ?_, fun hgeb ↦ ?_⟩
          · have h1 : u i ≤ u i_lo := hanti (Fin.le_def.mpr hge)
            have h2 : u i_hi ≤ u i := hanti (Fin.le_def.mpr (by dsimp [i_hi]; omega))
            linarith
          · have hn : ¬ 0 < u i := mt (hb_iff i).mp (by omega)
            linarith [(hbds i).1]
        · exfalso
          let lam1 := u i_lo
          let lam2 := u i_hi
          have hlam2_pos : 0 < lam2 := (hb_iff i_hi).mpr (by dsimp [i_hi]; omega)
          have hlam1_lt_z : lam1 < z :=
            lt_of_le_of_ne (hbds i_lo).2 (mt (ha_iff i_lo).mp (by dsimp [i_lo]; omega))
          let B1 := Finset.univ.filter (fun i : Fin s ↦ u i = lam1)
          let B2 := Finset.univ.filter (fun i : Fin s ↦ u i = lam2)
          have hB1_pos : (0 : ℝ) < (B1.card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i_lo, by simp [B1, lam1]⟩)
          have hB2_pos : (0 : ℝ) < (B2.card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i_hi, by simp [B2, lam2]⟩)
          have hB1_ge1 : (1 : ℝ) ≤ (B1.card : ℝ) :=
            Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i_lo, by simp [B1, lam1]⟩)
          have hB2_ge1 : (1 : ℝ) ≤ (B2.card : ℝ) :=
            Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i_hi, by simp [B2, lam2]⟩)
          let S_gaps := (Finset.univ.product Finset.univ).filter
            (fun pq : Fin s × Fin s ↦ u pq.2 < u pq.1)
          have hS_ne : (S_gaps.image (fun pq : Fin s × Fin s ↦ u pq.1 - u pq.2)).Nonempty :=
            Finset.Nonempty.image ⟨(i_lo, i_hi), by simp [S_gaps, hstrict]⟩ _
          let d_gap := (S_gaps.image (fun pq : Fin s × Fin s ↦ u pq.1 - u pq.2)).min' hS_ne
          have hd_pos : 0 < d_gap := by
            obtain ⟨pq, hpq, hd_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hS_ne)
            have hpq_lt : u pq.2 < u pq.1 := (Finset.mem_filter.mp hpq).2
            change 0 < d_gap; linarith
          let ε := min (min (z - lam1) lam2) (d_gap / 2)
          have hε_pos : 0 < ε := lt_min (lt_min (by linarith) hlam2_pos) (half_pos hd_pos)
          have hε_z1 : ε ≤ z - lam1 := (min_le_left _ _).trans (min_le_left _ _)
          have hε_l2 : ε ≤ lam2 := (min_le_left _ _).trans (min_le_right _ _)
          have hε_gap : 2 * ε ≤ d_gap := by
            linarith [min_le_right (min (z - lam1) lam2) (d_gap / 2)]
          let d1 := ε / (B1.card : ℝ)
          let d2 := ε / (B2.card : ℝ)
          have hd1_pos : 0 < d1 := div_pos hε_pos hB1_pos
          have hd1_le : d1 ≤ ε := div_le_self hε_pos.le hB1_ge1
          have hd2_pos : 0 < d2 := div_pos hε_pos hB2_pos
          have hd2_le : d2 ≤ ε := div_le_self hε_pos.le hB2_ge1
          have hpert_mem : ∀ (s1 s2 : ℝ), -ε ≤ s1 → s1 ≤ ε → -ε ≤ s2 → s2 ≤ ε →
              (B1.card : ℝ) * s1 + (B2.card : ℝ) * s2 = 0 →
              (fun i : Fin s ↦
                if u i = lam1 then u i + s1 else if u i = lam2 then u i + s2 else u i) ∈
                cappedSimplex s z A := by
            intro s1 s2 hs1_lo hs1_hi hs2_lo hs2_hi hbal
            rw [mem_cappedSimplex_iff]
            refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
            · split_ifs with h1 h2
              · exact ⟨by linarith [h1, hstrict], by linarith [h1]⟩
              · exact ⟨by linarith [h2], by linarith [h2, hstrict]⟩
              · exact hbds i
            · rcases eq_or_lt_of_le (hanti hij) with heq_ij | hlt_ij
              · simp [heq_ij]
              · have hgap_ij : d_gap ≤ u i - u j := Finset.min'_le _ (u i - u j)
                  (Finset.mem_image.mpr ⟨(i, j), by simp [S_gaps, hlt_ij], rfl⟩)
                have hvi : u i - ε ≤
                    (if u i = lam1 then u i + s1 else if u i = lam2 then u i + s2 else u i) := by
                  split_ifs <;> linarith
                have hvj :
                    (if u j = lam1 then u j + s1 else if u j = lam2 then u j + s2 else u j) ≤
                    u j + ε := by
                  split_ifs <;> linarith
                linarith
            · have hpt : ∀ i : Fin s,
                  (if u i = lam1 then u i + s1 else if u i = lam2 then u i + s2 else u i) =
                    u i + (if i ∈ B1 then s1 else 0) + (if i ∈ B2 then s2 else 0) := by
                intro i
                simp only [B1, B2, Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs <;> linarith [hstrict]
              simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter]
              simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
                nsmul_eq_mul, hsum]
              linarith
          have h1_mul : (B1.card : ℝ) * d1 = ε := mul_div_cancel₀ ε hB1_pos.ne'
          have h2_mul : (B2.card : ℝ) * d2 = ε := mul_div_cancel₀ ε hB2_pos.ne'
          let x : Fin s → ℝ := fun i ↦
            if u i = lam1 then u i + d1 else if u i = lam2 then u i + (-d2) else u i
          let y : Fin s → ℝ := fun i ↦
            if u i = lam1 then u i + (-d1) else if u i = lam2 then u i + d2 else u i
          have hx_mem : x ∈ cappedSimplex s z A :=
            hpert_mem d1 (-d2) (by linarith) hd1_le (by linarith) (by linarith) (by linarith)
          have hy_mem : y ∈ cappedSimplex s z A :=
            hpert_mem (-d1) d2 (by linarith) (by linarith) (by linarith) hd2_le (by linarith)
          have hne_xy : x ≠ y := fun heq ↦ by
            have hval := congrFun heq i_lo
            have h1 : x i_lo = lam1 + d1 := by simp [x, lam1]
            have h2 : y i_lo = lam1 + (-d1) := by simp [y, lam1]
            linarith
          have hmid : ∀ i : Fin s, 2 * u i = x i + y i := fun i ↦ by
            dsimp only [x, y]; split_ifs <;> ring
          exact hno_mid ⟨x, hx_mem, y, hy_mem, hne_xy, hmid⟩
  · rintro ⟨a, b, h, hab, hbs, hh0, hhz, hblocks⟩
    rintro ⟨x, hx_mem, y, hy_mem, hne_xy, hmid⟩
    rw [mem_cappedSimplex_iff] at hx_mem hy_mem
    obtain ⟨hxb, hx_anti, hx_sum⟩ := hx_mem
    obtain ⟨hyb, hy_anti, hy_sum⟩ := hy_mem
    apply hne_xy
    have hpre : ∀ i : Fin s, i.1 < a → x i = z ∧ y i = z := fun i hi ↦ by
      have hm := hmid i; rw [(hblocks i).1 hi] at hm
      exact ⟨by linarith [(hxb i).2, (hyb i).2], by linarith [(hxb i).2, (hyb i).2]⟩
    have hsuf : ∀ i : Fin s, b ≤ i.1 → x i = 0 ∧ y i = 0 := fun i hi ↦ by
      have hm := hmid i; rw [(hblocks i).2.2 hi] at hm
      exact ⟨by linarith [(hxb i).1, (hyb i).1], by linarith [(hxb i).1, (hyb i).1]⟩
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · funext i
      by_cases hia : i.1 < a
      · rw [(hpre i hia).1, (hpre i hia).2]
      · rw [(hsuf i (by omega)).1, (hsuf i (by omega)).2]
    · let i₀ : Fin s := ⟨a, lt_of_lt_of_le hlt_ab hbs⟩
      have hmid_const : ∀ i : Fin s, a ≤ i.1 → i.1 < b → x i = x i₀ ∧ y i = y i₀ := by
        intro i hge hlt
        have hxi : x i ≤ x i₀ := hx_anti (Fin.mk_le_mk.mpr hge)
        have hyi : y i ≤ y i₀ := hy_anti (Fin.mk_le_mk.mpr hge)
        have hmi := hmid i; rw [(hblocks i).2.1 hge hlt] at hmi
        have hmi₀ := hmid i₀; rw [(hblocks i₀).2.1 le_rfl hlt_ab] at hmi₀
        exact ⟨by linarith, by linarith⟩
      have hx_tot : ∑ i : Fin s, x i = (a : ℝ) * z + ((b - a : ℕ) : ℝ) * x i₀ :=
        sum_of_isThreeBlockExtreme hab hbs fun i ↦
          ⟨fun hi ↦ (hpre i hi).1, fun h1 h2 ↦ (hmid_const i h1 h2).1, fun hi ↦ (hsuf i hi).1⟩
      have hy_tot : ∑ i : Fin s, y i = (a : ℝ) * z + ((b - a : ℕ) : ℝ) * y i₀ :=
        sum_of_isThreeBlockExtreme hab hbs fun i ↦
          ⟨fun hi ↦ (hpre i hi).2, fun h1 h2 ↦ (hmid_const i h1 h2).2, fun hi ↦ (hsuf i hi).2⟩
      have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have heq_i₀ : x i₀ = y i₀ :=
        mul_left_cancel₀ hba_pos.ne' (by linarith)
      funext i
      by_cases hia : i.1 < a
      · rw [(hpre i hia).1, (hpre i hia).2]
      · by_cases hib : i.1 < b
        · rw [(hmid_const i (by omega) hib).1, (hmid_const i (by omega) hib).2, heq_i₀]
        · rw [(hsuf i (by omega)).1, (hsuf i (by omega)).2]

private lemma isCompact_cappedSimplex (s : ℕ) (z A : ℝ) : IsCompact (cappedSimplex s z A) := by
  let B : Set (Fin s → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 z
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hB ?_ ?_
  · rw [cappedSimplex_def]
    have h1 : IsClosed {u : Fin s → ℝ | ∀ i : Fin s, 0 ≤ u i ∧ u i ≤ z} := by
      have heq : {u : Fin s → ℝ | ∀ i : Fin s, 0 ≤ u i ∧ u i ≤ z} =
          ⋂ i : Fin s, ({u : Fin s → ℝ | 0 ≤ u i} ∩ {u : Fin s → ℝ | u i ≤ z}) := by
        ext u; simp
      rw [heq]
      exact isClosed_iInter fun i ↦
        (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
    have h2 : IsClosed {u : Fin s → ℝ | Antitone u} := by
      have heq : {u : Fin s → ℝ | Antitone u} =
          ⋂ (i : Fin s) (j : Fin s) (_ : i ≤ j), {u : Fin s → ℝ | u j ≤ u i} := by
        ext u; simp [Antitone]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply j) (continuous_apply i)
    have hsum_cont : Continuous (fun u : Fin s → ℝ ↦ ∑ i : Fin s, u i) := by fun_prop
    have h3 : IsClosed {u : Fin s → ℝ | ∑ i : Fin s, u i = A} :=
      isClosed_eq hsum_cont continuous_const
    exact h1.inter (h2.inter h3)
  · intro u hu
    rw [mem_cappedSimplex_iff] at hu
    intro i _
    exact hu.1 i

/-- Every continuous convex function $T$ on a nonempty monotone capped simplex $P_{s, A}(z)$
($z \ge 0$) attains its maximum at a vector $\mathbf{u}^* \in P_{s, A}(z)$ of three-block form
(`main.tex` lines 1305--1317). -/
theorem exists_isThreeBlockExtreme_maximizer {s : ℕ} {z A : ℝ} (hz : 0 ≤ z)
    (hne : (cappedSimplex s z A).Nonempty) {T : (Fin s → ℝ) → ℝ}
    (hT_cont : Continuous T) (hT_conv : ConvexOn ℝ (cappedSimplex s z A) T) :
    ∃ u ∈ cappedSimplex s z A,
      IsThreeBlockExtreme s z u ∧ ∀ v ∈ cappedSimplex s z A, T v ≤ T u := by
  have hcomp := isCompact_cappedSimplex s z A
  obtain ⟨u₁, hu₁_mem, hu₁_max⟩ := hcomp.exists_isMaxOn hne hT_cont.continuousOn
  let M := T u₁
  let Kmax : Set (Fin s → ℝ) := cappedSimplex s z A ∩ {u : Fin s → ℝ | T u = M}
  have hKmax_ne : Kmax.Nonempty := ⟨u₁, hu₁_mem, rfl⟩
  have hKmax_comp : IsCompact Kmax :=
    hcomp.inter_right (isClosed_eq hT_cont continuous_const)
  let W : (Fin s → ℝ) → ℝ := fun u ↦ ∑ i : Fin s, u i ^ 2
  have hW_cont : Continuous W := by fun_prop
  obtain ⟨u, ⟨hu_mem, hu_M⟩, hu_Wmax⟩ := hKmax_comp.exists_isMaxOn hKmax_ne hW_cont.continuousOn
  change T u = M at hu_M
  refine ⟨u, hu_mem, ?_, fun v hv ↦ ?_⟩
  · rw [← cappedSimplex_not_midpoint_iff hz hu_mem]
    rintro ⟨x, hx_mem, y, hy_mem, hxy_ne, hmid⟩
    have hx_le : T x ≤ M := isMaxOn_iff.mp hu₁_max x hx_mem
    have hy_le : T y ≤ M := isMaxOn_iff.mp hu₁_max y hy_mem
    have hu_comb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = u := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hmid i]
    have hconv_step : T u ≤ (1 / 2 : ℝ) * T x + (1 / 2 : ℝ) * T y := by
      rw [← hu_comb]
      exact hT_conv.2 hx_mem hy_mem (by norm_num) (by norm_num) (by norm_num)
    have hx_eq : T x = M := by linarith
    have hy_eq : T y = M := by linarith
    have hWx : W x ≤ W u := isMaxOn_iff.mp hu_Wmax x ⟨hx_mem, hx_eq⟩
    have hWy : W y ≤ W u := isMaxOn_iff.mp hu_Wmax y ⟨hy_mem, hy_eq⟩
    have hdiff_id : 2 * (W x + W y) - 4 * W u = ∑ i : Fin s, (x i - y i) ^ 2 := by
      dsimp only [W]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm := hmid i
      have hsq : (2 * u i) ^ 2 = (x i + y i) ^ 2 := by rw [hm]
      linarith [show 2 * (x i ^ 2 + y i ^ 2) - (x i + y i) ^ 2 = (x i - y i) ^ 2 by ring,
        show (2 * u i) ^ 2 = 4 * u i ^ 2 by ring]
    have hex_ne : ∃ i : Fin s, x i ≠ y i := by
      by_contra! hall
      exact hxy_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_ne
    have hpos_i₀ : 0 < (x i₀ - y i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
    have hsum_pos : 0 < ∑ i : Fin s, (x i - y i) ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
    linarith
  · rw [hu_M]
    exact isMaxOn_iff.mp hu₁_max v hv

end Papers.arxiv_2606_23351

end
